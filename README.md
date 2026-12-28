# shogi-retrograde

若島正『盤上のファンタジア』第1番の図が、先手番では決して現れないことを、SMTソルバーの[Z3](https://github.com/Z3Prover/z3)と定理証明系の[Lean 4](https://lean-lang.org/)で示すプロジェクトです。

![先手は2九玉、2六角、4九角、1六飛、3八香、3九香で持駒なし。後手は2七玉](images/problem.png)

この図は、▲3七香の1手詰に見えます。しかし、平手の初期局面から何手指しても、先手番としてはこの図にたどり着けません。作意は後手番局面での△2八金(または△2八銀)です。

チェスプロブレムにおいて、局面から過去の指し手を推理するテクニックを、[レトログレード解析](https://en.wikipedia.org/wiki/Retrograde_analysis)と呼びます。

| ディレクトリ | 内容 | 解説記事 |
| --- | --- | --- |
| [`z3`](z3) | 先手番の問題図から3手戻せる局面がないことを、Z3で判定する | [将棋の「直前の一手」を推理するレトログレード解析をZ3で解いてみた](ZENN_Z3_ARTICLE_URL) |
| [`lean4`](lean4) | 何手指しても先手番の問題図にたどり着けないことを、Lean 4で証明する | [将棋のレトログレード解析をZ3からLean 4へ　「何手指してもたどり着けない」を証明する](ZENN_LEAN4_ARTICLE_URL) |
| [`proofgame`](proofgame) | 初期局面から後手番の問題図に至る127手の棋譜 | |

<!-- TODO: 記事を公開したら ZENN_Z3_ARTICLE_URL と ZENN_LEAN4_ARTICLE_URL を置き換える -->

## Z3

[uv](https://docs.astral.sh/uv/)を導入し、`z3`で次のコマンドを実行します。

```bash
$ cd z3
$ uv run ./src/retrograde_z3.py
先手番の問題図から1手戻す: sat
先手番の問題図から2手戻す: sat
先手番の問題図から3手戻す: unsat
後手番の問題図から3手戻す: sat
```

3行目の`unsat`は、先手番の問題図から3手戻せる局面が1つもないことを示します。初期局面の40枚の駒が問題図の7枚に減るには33手以上かかるので、実際の対局で問題図が現れれば、必ず3手戻せるはずです。したがって、先手番の問題図にはたどり着けません。

探索の結果と、1手の規則`step`が合法手を取りこぼさないことは、次のコマンドで確かめます。

```bash
uv run pytest
```

## Lean 4

[Lean](https://lean-lang.org/install/)を導入し、`lean4`で次のコマンドを実行します。

```bash
cd lean4
lake build
```

エラーなく終われば、`Wakashima.lean`にある次の定理の証明が正しいと、Leanのカーネル(証明の型検査器)が確認したことになります。

```lean
theorem sente_turn_unreachable : ¬ Reachable initial Step ⟨problem, 0, sente⟩
```

「初期局面`initial`から、1手の規則`Step`で何手進めても、先手の持駒が0枚で先手番の問題図にはたどり着けない」という主張です。証明は、次の定理を組み合わせています。

| 定理 | 内容 |
| --- | --- |
| `noCheck_of_reachable` | たどり着ける局面では、手番でない側の玉に王手が掛かっていない |
| `last_two` | 0手と1手ではたどり着けない局面なら、たどり着く手順には必ず最後の2手がある |
| `lastGote_complete` | 最後の2手が存在するなら、逆算した候補は空ではない |
| `candidates_empty` | 逆算した候補は空である(計算の結果) |

逆算の関数は、`Try.lean`の式を書き換えながら試せます。`Step`が合法手を取りこぼさないことは、`crosscheck.py`で照合します。

```bash
lake env lean Try.lean
./crosscheck.py
```

## 棋譜

`proofgame.kif`(KIF形式)と`proofgame.txt`(USI形式)は同じ棋譜です。全手が合法であることは、次のコマンドで確かめます。

```bash
./proofgame/proofgame.py
```

## 前提

- Z3の`step`とLean 4の`Step`は、二歩、打ち歩詰め、行き所のない駒、持駒の種類などを調べないので、実際の将棋より多くの手を認めます(過大近似)。
- 多くの手を認めても先手番の問題図にはたどり着けないので、指せる手がもっと少ない実際の将棋でもたどり着けません。
- ただし、この結論は、Z3とLean 4のどちらの規則も合法手を見落としていないことが前提です。この前提は証明していませんが、棋譜に現れる128局面の合法手26,071手を[python-shogi](https://github.com/gunyarakun/python-shogi)で列挙し、どちらの規則もすべて認めることを確かめました。

## 参考

- [『盤上のファンタジア』(若島正、河出書房新社)](https://www.kawade.co.jp/np/isbn/9784309278773/)
- [「超簡単？実は･･･ 若島正作『盤上のファンタジア』第１番」(YouTube)](https://www.youtube.com/watch?v=6yyEv84p5v0)

## ライセンス

[MIT](LICENSE)
