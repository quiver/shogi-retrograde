"""探索の結果と、step が合法手を取りこぼさないことを確かめる。"""

from functools import cache
from pathlib import Path

import pytest
import shogi
from z3 import Int, Solver, sat, unsat

from retrograde_z3 import GOTE, PROBLEM, SENTE, new_board, same, search, step

GAME = Path(__file__).parents[2] / "proofgame" / "proofgame.txt"
MOVES = GAME.read_text().split()

B, B2 = new_board("b"), new_board("c")
HAND, HAND2 = Int("hand"), Int("hand2")


@pytest.mark.parametrize(
    "n, turn, expected",
    [(1, SENTE, sat), (2, SENTE, sat), (3, SENTE, unsat), (3, GOTE, sat)],
)
def test_search(n, turn, expected):
    assert search(n, turn) == expected


def board_after(ply):
    """棋譜を ply 手目まで進めた盤面"""
    board = shogi.Board()
    for usi in MOVES[:ply]:
        move = shogi.Move.from_usi(usi)
        assert move in board.legal_moves, usi
        board.push(move)
    return board


def snapshot(board):
    """python-shogi の盤面を、(マス -> 駒, 先手の持駒の枚数) に直す"""
    cells = {
        (9 - s % 9) * 10 + s // 9 + 1: p.piece_type + 16 * p.color
        for s in shogi.SQUARES
        if (p := board.piece_at(s))
    }
    return cells, sum(board.pieces_in_hand[shogi.BLACK].values())


def test_proofgame_reaches_problem():
    """棋譜は合法手だけで後手番の問題図に着く"""
    board = board_after(len(MOVES))
    assert len(MOVES) == 127
    assert snapshot(board) == (PROBLEM, 0)
    assert board.turn == GOTE


@cache
def transition(side):
    solver = Solver()
    solver.add(step(0, side, B, HAND, B2, HAND2))
    return solver


@pytest.mark.parametrize("ply", range(len(MOVES) + 1))
def test_step_accepts_legal_moves(ply):
    """python-shogi が合法とする手を、step がすべて認める"""
    board = board_after(ply)
    solver = transition(board.turn)
    cells, hand = snapshot(board)
    missed = []
    solver.push()
    solver.add(same(B, cells), HAND == hand)
    for move in list(board.legal_moves):
        board.push(move)
        cells, hand = snapshot(board)
        board.pop()
        solver.push()
        solver.add(same(B2, cells), HAND2 == hand)
        if solver.check() != sat:
            missed.append(move.usi())
        solver.pop()
    solver.pop()
    assert missed == []
