import Wakashima
open Side

/-!
記事の計算を、式を書き換えながら試すためのファイル。
VS Codeでは、#evalの行にカーソルを置くと、結果がInfoViewに表示される。
CLIでは、`lake env lean Try.lean`で実行する。初回だけ、先に`lake build Wakashima`が必要。
-/

-- 後手玉を3六へ戻したときの、先手の一手の候補の数。36を17、18、28、37に変えて試せる
#eval (undoSente (undoKing problem 36 none) 0).length

-- 不変条件に反するものを捨てた残り
#eval lastSente (undoKing problem 36 none) 0

-- すべての移動元を調べた結果
#eval lastGote problem 0
