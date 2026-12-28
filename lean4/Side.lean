/-!
記事の「定義と定理の読み方」のコードを試すためのファイル。
VS Codeでは、#evalの行にカーソルを置くと、結果がInfoViewに表示される。
CLIでは、`lean Side.lean`で実行する。
-/

-- 先手と後手のどちらの側かを表す型。derivingは、値の比較と表示の方法を自動で用意する
inductive Side | sente | gote deriving DecidableEq, Repr

-- Side.senteを、senteと短く書けるようにする
open Side

-- 相手の側を返す関数
def Side.other : Side → Side
  | sente => gote
  | gote => sente

-- 先手の相手は後手
theorem sente_other : sente.other = gote := rfl

-- どちらの側でも、2回交代すると元に戻る
theorem other_other (s : Side) : s.other.other = s := by
  cases s with
  | sente => rfl
  | gote => rfl

-- 先手の相手
#eval sente.other

-- 先手の相手の相手
#eval sente.other.other
