#!/usr/bin/env -S uv run --script
# /// script
# requires-python = "==3.15.*"
# dependencies = ["python-shogi==1.2.2"]
# ///
"""Wakashima.lean の Step が、本物の合法手を取りこぼしていないかを照合する。

proofgame.txt の全局面で、python-shogi が合法とする手をすべて書き出し、
それぞれが Step の条件を満たすかを Lean に計算させる。lean コマンドが必要。
"""

import subprocess
import tempfile
from pathlib import Path

import shogi

HERE = Path(__file__).resolve().parent
GAME = HERE.parent / "proofgame" / "proofgame.txt"
KINDS = [
    "",
    "pawn",
    "lance",
    "knight",
    "silver",
    "gold",
    "bishop",
    "rook",
    "king",
    "proPawn",
    "proLance",
    "proKnight",
    "proSilver",
    "horse",
    "dragon",
]
SIDES = ["sente", "gote"]
CHECK = """
/-- Step の各条件をそのまま計算する。手は (打つなら none, 行き先, 動く前, 動いた後) -/
def accepts (b : Board) (c : Side) : Option Sq × Sq × Kind × Kind → Bool
  | (none, t, k, _) => onBoard t && b t == none && k != king && unpromote k == none &&
      !inCheck (put b t (some (c, k))) c
  | (some s, t, k, k') => onBoard s && b s == some (c, k) && (reach b s c k).contains t &&
      allKinds.all (fun j => b t != some (c, j)) && (k' == k || unpromote k' == some k) &&
      !inCheck (put (put b s none) t (some (c, k'))) c
"""


def number(s):
    return (9 - s % 9) * 10 + s // 9 + 1  # 2七 を 27 と書く


def lean_move(board, m):
    if m.drop_piece_type:
        kind = KINDS[m.drop_piece_type]
        return f"(none, {number(m.to_square)}, {kind}, {kind})"
    kind = board.piece_type_at(m.from_square)
    after = shogi.PIECE_PROMOTED[kind] if m.promotion else kind
    return f"(some {number(m.from_square)}, {number(m.to_square)}, {KINDS[kind]}, {KINDS[after]})"


def lean_board(board):
    return ", ".join(
        f"({number(s)}, {SIDES[p.color]}, {KINDS[p.piece_type]})"
        for s in shogi.SQUARES
        if (p := board.piece_at(s))
    )


board, rows, total = shogi.Board(), [], 0
for usi in [*GAME.read_text().split(), None]:
    moves = [lean_move(board, m) for m in board.legal_moves]
    total += len(moves)
    rows.append(
        f"#eval ([{', '.join(moves)}].filter fun m => "
        f"!accepts (ofList [{lean_board(board)}]) {SIDES[board.turn]} m).length"
    )
    if usi:
        board.push_usi(usi)

model = (HERE / "Wakashima.lean").read_text().split("/-! ## 6.")[0]
with tempfile.TemporaryDirectory() as d:
    path = Path(d) / "check.lean"
    path.write_text(model + CHECK + "\n".join(rows))
    out = subprocess.run(["lean", str(path)], capture_output=True, text=True, cwd=HERE)
missed = out.stdout.split()
assert len(missed) == len(rows) and all(x.isdigit() for x in missed), out.stdout[:2000]
print(
    f"{len(rows)}局面の合法手{total}手のうち、Step が認めない手: {sum(map(int, missed))}"
)
assert not any(map(int, missed)), "Step が認めない合法手がある"

mates = []
for m in list(board.legal_moves):  # board は後手番の問題図
    board.push(m)
    if board.is_checkmate():
        mates.append(m.usi())
    board.pop()
print("後手番の一手詰:", *mates)
