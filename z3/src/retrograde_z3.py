"""先手番の問題図から3手戻せる局面が、1つもないことを Z3 で確かめる。

本物の合法手をすべて含むように、将棋の規則の一部を緩めて式にしている。
"""

from z3 import (
    ULE,
    And,
    BitVec,
    BitVecs,
    BitVecVal,
    Bool,
    If,
    Implies,
    Int,
    Not,
    Or,
    PbEq,
    Solver,
)

SENTE, GOTE = 0, 1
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
UNPROMOTE = {
    "proPawn": "pawn",
    "proLance": "lance",
    "proKnight": "knight",
    "proSilver": "silver",
    "horse": "bishop",
    "dragon": "rook",
}
SQUARES = [f * 10 + r for f in range(1, 10) for r in range(1, 10)]  # 2七 を 27 と書く


def piece(side, kind):
    """マスの中身を表す数。空きは 0、先手の駒は 1..14、後手の駒は 17..30"""
    return KINDS.index(kind) + 16 * side


# ---- 駒の利き ----

ORTH = [(0, -1), (0, 1), (-1, 0), (1, 0)]
DIAG = [(-1, -1), (-1, 1), (1, -1), (1, 1)]


def directions(side, kind):
    """(方向の一覧, 進める最大のマス数) を並べる"""
    f = -1 if side == SENTE else 1
    gold = ORTH + [(-1, f), (1, f)]
    return {
        "pawn": [([(0, f)], 1)],
        "lance": [([(0, f)], 8)],
        "knight": [([(-1, 2 * f), (1, 2 * f)], 1)],
        "silver": [([(0, f)] + DIAG, 1)],
        "bishop": [(DIAG, 8)],
        "rook": [(ORTH, 8)],
        "king": [(ORTH + DIAG, 1)],
        "horse": [(DIAG, 8), (ORTH, 1)],
        "dragon": [(ORTH, 8), (DIAG, 1)],
    }.get(kind, [(gold, 1)])


# (side, s, t) -> {途中のマス: s から t に利く駒の一覧}
LINES = {}
for side in (SENTE, GOTE):
    for s in SQUARES:
        for kind in KINDS[1:]:
            for dirs, limit in directions(side, kind):
                for df, dr in dirs:
                    between, f, r = (), s // 10 + df, s % 10 + dr
                    while 1 <= f <= 9 and 1 <= r <= 9 and len(between) < limit:
                        t = f * 10 + r
                        LINES.setdefault((side, s, t), {}).setdefault(
                            between, []
                        ).append(piece(side, kind))
                        between, f, r = between + (t,), f + df, r + dr


def attacks(b, side, s, t):
    """s にある side の駒が t に利く"""
    return Or(
        [
            And(Or([b[s] == p for p in pieces]), *[b[m] == 0 for m in between])
            for between, pieces in LINES.get((side, s, t), {}).items()
        ]
    )


def in_check(b, side):
    """side の玉に王手が掛かっている"""
    return Or(
        [
            And(b[t] == piece(side, "king"), attacks(b, 1 - side, s, t))
            for t in SQUARES
            for s in SQUARES
            if (1 - side, s, t) in LINES
        ]
    )


# ---- 1手の遷移 ----


def new_board(name):
    return {s: BitVec(f"{name}_{s}", 5) for s in SQUARES}


def valid(b):
    return And([And(ULE(b[s], 30), b[s] != 15, b[s] != 16) for s in SQUARES])


def owned(p, side):
    return Or([p == piece(side, k) for k in KINDS[1:]])


def step(n, side, b, hand, b2, hand2):
    """side が1手指すと、盤 b、先手の持駒 hand が、盤 b2、持駒 hand2 になる"""
    drop = Bool(f"drop{n}")  # 駒を打つ手か
    src = {s: Bool(f"src{n}_{s}") for s in SQUARES}  # 移動元
    dst = {s: Bool(f"dst{n}_{s}") for s in SQUARES}  # 行き先
    k, k2 = BitVecs(f"k{n} k2{n}", 5)  # 動く前と後の駒
    rules = [
        PbEq([(v, 1) for v in src.values()], 1),
        PbEq([(v, 1) for v in dst.values()], 1),
    ]

    droppable = [
        piece(side, x) for x in KINDS[1:] if x != "king" and x not in UNPROMOTE
    ]
    promote = [
        And(k == piece(side, x), k2 == piece(side, y)) for y, x in UNPROMOTE.items()
    ]
    rules.append(
        If(drop, And(k2 == k, Or([k == p for p in droppable])), Or(k2 == k, *promote))
    )

    for t in SQUARES:
        rules.append(Implies(dst[t], If(drop, b[t] == 0, Not(owned(b[t], side)))))
        rules.append(Implies(And(Not(drop), src[t]), And(b[t] == k, owned(k, side))))
        rules += [
            Implies(And(Not(drop), src[s], dst[t]), attacks(b, side, s, t))
            for s in SQUARES
        ]
        left = And(Not(drop), src[t])
        rules.append(b2[t] == If(dst[t], k2, If(left, BitVecVal(0, 5), b[t])))

    capture = And(Not(drop), Or([And(dst[t], b[t] != 0) for t in SQUARES]))
    if side == SENTE:
        rules.append(
            hand2 == If(drop, If(hand > 0, hand - 1, 0), If(capture, hand + 1, hand))
        )
    else:
        rules.append(hand2 == hand)
    rules.append(Not(in_check(b2, side)))  # 自玉を王手にさらす手は反則
    return And(rules)


# ---- 問題図 ----

PROBLEM = {
    27: piece(GOTE, "king"),
    29: piece(SENTE, "king"),
    26: piece(SENTE, "bishop"),
    49: piece(SENTE, "bishop"),
    16: piece(SENTE, "rook"),
    38: piece(SENTE, "lance"),
    39: piece(SENTE, "lance"),
}


def same(b, position):
    return And([b[s] == position.get(s, 0) for s in SQUARES])


# ---- 探索 ----


def search(n, turn):
    """turn 番の問題図に、n 手で着く手順を探す。問題図より前の局面はすべて変数"""
    solver = Solver()
    boards = [new_board(f"b{i}") for i in range(n + 1)]
    hands = [Int(f"hand{i}") for i in range(n + 1)]
    sides = [(turn + n - i) % 2 for i in range(n)]  # i 手目を指す側
    solver.add(*[valid(b) for b in boards], *[h >= 0 for h in hands])
    for i, side in enumerate(sides):
        solver.add(step(i, side, boards[i], hands[i], boards[i + 1], hands[i + 1]))
    solver.add(same(boards[n], PROBLEM), hands[n] == 0)
    return solver.check()


if __name__ == "__main__":
    for name, n, turn in [
        ("先手番の問題図から1手戻す", 1, SENTE),
        ("先手番の問題図から2手戻す", 2, SENTE),
        ("先手番の問題図から3手戻す", 3, SENTE),
        ("後手番の問題図から3手戻す", 3, GOTE),
    ]:
        print(f"{name}: {search(n, turn)}", flush=True)
