#!/usr/bin/env -S uv run --script
# /// script
# requires-python = "==3.15.*"
# dependencies = ["python-shogi==1.2.2"]
# ///
"""平手の初期局面から、後手番の問題図に至る棋譜を探す。

./proofgame.py [棋譜]          棋譜が合法で、問題図に着くことを検査する
./proofgame.py search [棋譜]   棋譜をビームサーチで探し、[棋譜] に上書きする
./proofgame.py kif [棋譜]      棋譜を KIF 形式に直し、拡張子を .kif に変えたファイルに書く

[棋譜] は USI 形式の指し手を空白か改行で区切ったファイル。省くと proofgame.txt を使う。
途中から手を変えた手順(VARIANTS)は、proofgame.txt のときだけ検査する。

双方が協力して進める。問題図に要らない駒は、先手が取って打ち、後手玉が取る。
指し手の生成と合法性の判定は python-shogi に任せる。
"""

import sys
from collections import Counter
from pathlib import Path

import shogi
from shogi import KIF

KIFU = Path(__file__).with_name("proofgame.txt")
GOAL = "9/9/9/9/9/7BR/7k1/6L2/5BLK1 w r4g4s4n2l18p"
# 途中から手を変えた2つの手順: (元の棋譜を使う手数, 続きの手, 着く局面)
VARIANTS = {
    "最後の手が違う手順": (
        116,
        "L*3i 7e6d L*3h 6d5d 1f1h 5d4e 2f3g 4e3f 3g2f 3f2g 1h1f",
        GOAL,
    ),
    "先手が歩を持つ手順": (
        120,
        "2f3g P*2f L*3h 5d4e L*3i 4e3f 3g2f 3f2g",
        GOAL.replace(" w r4g4s4n2l18p", " b Pr4g4s4n2l17p"),
    ),
}
WIDTH = 60
NEED = {shogi.ROOK: 1, shogi.BISHOP: 2, shogi.LANCE: 2}  # 先手に残す駒


def sq(file, rank):
    return (rank - 1) * 9 + 9 - file


TARGET = {sq(2, 6): shogi.BISHOP, sq(4, 9): shogi.BISHOP, sq(1, 6): shogi.ROOK}
SENTE_KING, GOTE_KING = sq(2, 9), sq(3, 6)


def dist(a, b):
    return max(abs(a % 9 - b % 9), abs(a // 9 - b // 9))


def cost(board):
    """問題図の3手前までに残っている仕事の量"""
    kings = board.king_squares
    enemy, extra, total = [], [], 0.0
    have, colors = Counter(), set()
    for s in shogi.SQUARES:
        p = board.piece_at(s)
        if p is None or p.piece_type == shogi.KING:
            continue
        if p.color == shogi.WHITE:
            enemy.append(s)
        elif p.piece_type == shogi.ROOK and not have[shogi.ROOK]:
            have[shogi.ROOK] += 1
        # 2六と4九はマスの色が違う
        elif p.piece_type == shogi.BISHOP and s % 2 not in colors:
            have[shogi.BISHOP] += 1
            colors.add(s % 2)
        else:
            extra.append(s)
    hand = board.pieces_in_hand[shogi.BLACK]
    for t, n in hand.items():
        keep = min(n, NEED.get(t, 0) - have[t])
        have[t] += keep
        total += 2 * (n - keep)
    for t, n in NEED.items():  # 後手の持駒に渡った必要な駒
        on_board = sum(board.piece_at(s).piece_type in (t, t + 8) for s in enemy)
        total += 4 * max(0, n - have[t] - on_board)
    total += 3 * len(enemy) + len(extra)
    if extra:
        total += 0.08 * min(dist(kings[shogi.WHITE], s) for s in extra)
    if enemy:
        mine = [
            s
            for s in shogi.SQUARES
            if (p := board.piece_at(s))
            and p.color == shogi.BLACK
            and p.piece_type in (shogi.ROOK, shogi.BISHOP)
        ]
        if mine:
            total += 0.04 * min(dist(a, b) for a in mine for b in enemy)
    weight = 0.3 if total > 1 else 1
    left = sum(
        1 for s, t in TARGET.items() if board.piece_at(s) != shogi.Piece(t, shogi.BLACK)
    )
    total += weight * (
        0.5 * left
        + 0.2 * dist(kings[shogi.BLACK], SENTE_KING)
        + 0.2 * dist(kings[shogi.WHITE], GOTE_KING)
    )
    return total


def ready(board):
    """▲3八香打 △2七玉 ▲3九香打 で問題図になる局面"""
    for usi in ("L*3h", "3f2g", "L*3i"):
        if not board.is_legal(shogi.Move.from_usi(usi)):
            for _ in range(("L*3h", "3f2g", "L*3i").index(usi)):
                board.pop()
            return False
        board.push_usi(usi)
    done = board.sfen().rsplit(" ", 1)[0] == GOAL
    for _ in range(3):
        board.pop()
    return done


def search():
    beam, seen = [(0, shogi.Board().sfen(), ())], set()
    for ply in range(600):
        nxt = {}
        for _, sfen, moves in beam:
            board = shogi.Board(sfen)
            if board.turn == shogi.BLACK and ready(board):
                return [*moves, "L*3h", "3f2g", "L*3i"]
            for m in list(board.legal_moves):
                p = m.from_square is not None and board.piece_type_at(m.from_square)
                if m.promotion and p in (shogi.ROOK, shogi.BISHOP):
                    continue
                if (
                    m.drop_piece_type
                    and board.turn == shogi.WHITE
                    and m.drop_piece_type not in NEED
                ):
                    continue
                board.push(m)
                key = board.sfen().rsplit(" ", 1)[0]
                if key not in seen and key not in nxt:
                    nxt[key] = (cost(board), board.sfen(), (*moves, m.usi()))
                board.pop()
        beam = sorted(nxt.values(), key=lambda x: x[0])[:WIDTH]
        seen.update(b[1].rsplit(" ", 1)[0] for b in beam)
        if ply % 10 == 0:
            print(ply, round(beam[0][0], 2), beam[0][1], flush=True)
    raise SystemExit("見つかりませんでした")


def check(moves, goal=GOAL):
    board, count = shogi.Board(), Counter()
    for n, usi in enumerate(moves, 1):
        assert board.is_legal(shogi.Move.from_usi(usi)), f"{n}手目 {usi} は反則"
        board.push_usi(usi)
        count[board.sfen().rsplit(" ", 1)[0]] += 1
    assert board.sfen().rsplit(" ", 1)[0] == goal, board.sfen()
    turn = "後手番" if board.turn == shogi.WHITE else "先手番"
    hand = "" if goal == GOAL else "(先手の持駒は歩1枚)"
    print(f"{len(moves)}手すべて合法。最後の局面は{turn}の問題図{hand}")
    print("同じ局面の最大出現回数:", max(count.values()))
    print("最後の5手:", *moves[-5:])


def to_kif(moves):
    """KIF 形式の棋譜にする。書いた棋譜を読み直し、元の手順と一致することも確かめる"""
    board = shogi.Board()
    names = "歩 香 桂 銀 金 角 飛 玉 と 成香 成桂 成銀 馬 龍".split()
    lines = ["手合割：平手", "先手：", "後手：", "手数----指手---------消費時間--"]
    last = None
    for n, usi in enumerate(moves, 1):
        m = shogi.Move.from_usi(usi)
        to = m.to_square
        place = (
            "同　"
            if to == last
            else "１２３４５６７８９"[8 - to % 9] + "一二三四五六七八九"[to // 9]
        )
        if m.from_square is None:
            text = place + names[m.drop_piece_type - 1] + "打"
        else:
            s = m.from_square
            text = (
                place
                + names[board.piece_type_at(s) - 1]
                + ("成" if m.promotion else "")
                + f"({9 - s % 9}{s // 9 + 1})"
            )
        lines.append(f"{n:>4} {text}")
        board.push(m)
        last = to
    kif = "\n".join(lines) + "\n"
    assert KIF.Parser.parse_str(kif)[0]["moves"] == moves, (
        "KIF を読み直した手順が一致しない"
    )
    return kif


args = sys.argv[1:]
mode = args.pop(0) if args and args[0] in ("search", "kif") else "check"
if len(args) > 1 or args and args[0].startswith("-"):
    raise SystemExit(__doc__)
path = Path(args[0]) if args else KIFU
if mode == "search":
    found = search()
    path.write_text(
        "\n".join(" ".join(found[i : i + 10]) for i in range(0, len(found), 10)) + "\n"
    )
game = path.read_text().split()
check(game)
if mode == "kif":
    path.with_suffix(".kif").write_text(to_kif(game))
if path.resolve() == KIFU.resolve():
    for name, (n, rest, goal) in VARIANTS.items():
        print(f"\n{name}")
        check(game[:n] + rest.split(), goal)
