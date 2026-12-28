/-
若島正『盤上のファンタジア』第1番: 「この局面は先手番ではありえない」ことの証明
図面の出典: https://shogipenclublog.com/blog/2013/09/10/若島正さんの一手詰/
実行: lean Wakashima.lean   (Lean 4.37.1 で確認。Mathlib は不要)
-/

/-! ## 1. 到達可能性 (将棋に限らない一般論) -/

/-- 初期状態 init から遷移 Step を0回以上たどって着ける状態 -/
inductive Reachable {S : Type} (init : S) (Step : S → S → Prop) : S → Prop
  | start : Reachable init Step init
  | next {q p} : Reachable init Step q → Step q p → Reachable init Step p

/-- 0手と1手ではたどり着けない状態なら、たどり着く手順には必ず最後の2手がある -/
theorem last_two {S : Type} {init goal : S} {Step : S → S → Prop}
    (h : Reachable init Step goal) (h0 : goal ≠ init) (h1 : ¬ Step init goal) :
    ∃ q r, Reachable init Step q ∧ Step q r ∧ Step r goal := by
  cases h with
  | start => exact absurd rfl h0
  | next hr s2 =>
    cases hr with
    | start => exact absurd s2 h1
    | next hq s1 => exact ⟨_, _, hq, s1, s2⟩

/-! ## 2. 盤と駒の利き -/

inductive Side | sente | gote deriving DecidableEq, Repr

inductive Kind
  | pawn | lance | knight | silver | gold | bishop | rook | king
  | proPawn | proLance | proKnight | proSilver | horse | dragon
  deriving DecidableEq, Repr

open Side Kind

def Side.other : Side → Side
  | sente => gote
  | gote => sente

abbrev Sq := Nat                             -- 2七 を 27 と書く (十の位が筋、一の位が段)
abbrev Board := Sq → Option (Side × Kind)    -- マスを渡すと、そこにある駒を返す

def onBoard (s : Sq) : Bool := 11 ≤ s && s ≤ 99 && s % 10 != 0
def squares : List Sq := (List.range 100).filter onBoard

def ofList (l : List (Sq × Side × Kind)) : Board := fun s => l.lookup s

/-- マス s の中身を p に置き換えた盤 -/
def put (b : Board) (s : Sq) (p : Option (Side × Kind)) : Board :=
  fun t => if t = s then p else b t

abbrev Dir := Sq → Sq                        -- 盤外に出た結果は onBoard で捨てる

/-- side から見て n マス前。盤外に出るときは 0 (盤外) -/
def ahead (n : Nat) : Side → Dir
  | sente, s => if s % 10 ≤ n then 0 else s - n
  | gote,  s => if s % 10 + n > 9 then 0 else s + n

def orth : List Dir := [(· - 1), (· + 1), (· - 10), (· + 10)]
def diag : List Dir := [(· - 11), (· - 9), (· + 9), (· + 11)]
def leftRight (d : Dir) : List Dir := [(d · - 10), fun s => if d s = 0 then 0 else d s + 10]

/-- 1マスだけ動く方向 -/
def steps (side : Side) : Kind → List Dir
  | pawn => [ahead 1 side]
  | knight => leftRight (ahead 2 side)
  | silver => ahead 1 side :: diag
  | gold | proPawn | proLance | proKnight | proSilver => orth ++ leftRight (ahead 1 side)
  | king => orth ++ diag
  | horse => orth
  | dragon => diag
  | lance | bishop | rook => []

/-- 何マスでも動く方向 -/
def slides (side : Side) : Kind → List Dir
  | lance => [ahead 1 side]
  | bishop | horse => diag
  | rook | dragon => orth
  | _ => []

/-- s から方向 d へ、最初の駒にぶつかるマスまで進む -/
def ray (b : Board) (d : Dir) : Nat → Sq → List Sq
  | 0, _ => []
  | n + 1, s =>
    let t := d s
    if !onBoard t then [] else
    if (b t).isSome then [t] else t :: ray b d n t

/-- s にある駒の利き -/
def reach (b : Board) (s : Sq) (side : Side) (k : Kind) : List Sq :=
  ((steps side k).map (· s) ++ (slides side k).flatMap fun d => ray b d 8 s).filter onBoard

/-- side の玉に相手の駒の利きがある -/
def inCheck (b : Board) (side : Side) : Bool :=
  squares.any fun k => b k == some (side, king) &&
    squares.any fun s => match b s with
      | some (c, kind) => c != side && (reach b s c kind).contains k
      | none => false

/-! ## 3. 指し手 (順方向) -/

structure State where
  board : Board
  hand  : Nat              -- 先手の持駒の枚数
  turn  : Side

def unpromote : Kind → Option Kind
  | proPawn => some pawn | proLance => some lance | proKnight => some knight
  | proSilver => some silver | horse => some bishop | dragon => some rook
  | _ => none

/-- 1手進む。本物の将棋の合法手をすべて含むように、ルールの一部だけを課す。
    省いたもの: 二歩、打ち歩詰め、行き所のない駒、成れる段、持駒の種類、後手の持駒の有無 -/
inductive Step : State → State → Prop
  /-- 駒を打つ -/
  | drop {q : State} {t : Sq} {k : Kind} {hand : Nat} :
      onBoard t → q.board t = none → k ≠ king → unpromote k = none →
      hand = (if q.turn = sente then q.hand - 1 else q.hand) →
      inCheck (put q.board t (some (q.turn, k))) q.turn = false →
      Step q ⟨put q.board t (some (q.turn, k)), hand, q.turn.other⟩
  /-- 駒を s から t へ動かす。k は動く前、k' は動いた後の種類 -/
  | move {q : State} {s t : Sq} {k k' : Kind} {hand : Nat} :
      onBoard s → q.board s = some (q.turn, k) → t ∈ reach q.board s q.turn k →
      (∀ j, q.board t ≠ some (q.turn, j)) → (k' = k ∨ unpromote k' = some k) →
      hand = (if q.turn = sente ∧ q.board t ≠ none then q.hand + 1 else q.hand) →
      inCheck (put (put q.board s none) t (some (q.turn, k'))) q.turn = false →
      Step q ⟨put (put q.board s none) t (some (q.turn, k')), hand, q.turn.other⟩

/-- 不変条件: 手番でない側の玉に、王手は掛かっていない -/
def NoCheck (p : State) : Prop := inCheck p.board p.turn.other = false

/-- 自玉を王手にさらす手は指せないので、1手指した後の局面は必ず不変条件を満たす -/
theorem noCheck_of_step {q p : State} (h : Step q p) : NoCheck p := by
  cases h <;> (unfold NoCheck; cases hq : q.turn <;> simp_all [Side.other])

/-! ## 4. 問題図と初期局面 -/

def problem : Board := ofList
  [(27, gote, king),
   (29, sente, king), (26, sente, bishop), (49, sente, bishop),
   (16, sente, rook), (38, sente, lance), (39, sente, lance)]

def backRank : List Kind := [lance, knight, silver, gold, king, gold, silver, knight, lance]

def initial : State where
  board := ofList <|
    [(28, sente, rook), (88, sente, bishop), (82, gote, rook), (22, gote, bishop)] ++
    [10, 20, 30, 40, 50, 60, 70, 80, 90].flatMap (fun f =>
      [(f + 7, sente, pawn), (f + 3, gote, pawn)]) ++
    ([10, 20, 30, 40, 50, 60, 70, 80, 90].zip backRank).flatMap (fun (f, k) =>
      [(f + 9, sente, k), (f + 1, gote, k)])
  hand := 0
  turn := sente

/-- 初期局面からたどり着ける局面は、すべて不変条件を満たす -/
theorem noCheck_of_reachable {p : State} (h : Reachable initial Step p) : NoCheck p := by
  cases h with
  | start => unfold NoCheck; decide +kernel
  | next _ st => exact noCheck_of_step st

/-! ## 5. 一手戻す (逆方向) -/

/-- 先手が指した一手の記録。src = none は駒打ち -/
structure Move where
  src : Option Sq
  dst : Sq
  kind : Kind            -- 動く前の駒種
  capture : Bool
  deriving DecidableEq, Repr

/-- 先手の最後の一手を戻した盤の候補をすべて並べる。
    駒を取る手は、取った駒が持駒に残るので、持駒があるときだけ候補になる。
    取られた駒の種類は区別せず、マスをふさぐ後手の歩で代表させる。
    動く前のマスは、t に向きを逆にした同じ駒を置いたときの利きから求める (reach_reverse)。 -/
def undoSente (b : Board) (hand : Nat) : List (Move × Board) :=
  squares.flatMap fun t => match b t with
    | some (sente, k') =>
      let rest := put b t none
      let drops := if k' = king ∨ unpromote k' ≠ none then [] else [(⟨none, t, k', false⟩, rest)]
      let moves := (k' :: (unpromote k').toList).flatMap fun k =>
        (reach rest t gote k).flatMap fun s =>
          if b s ≠ none then [] else
          (if hand = 0 then [false] else [false, true]).map fun cap =>
            (⟨some s, t, k, cap⟩,
              put (if cap then put b t (some (gote, pawn)) else rest) s (some (sente, k)))
      drops ++ moves
    | _ => []

/-- 先手の最後の一手として矛盾しないもの -/
def lastSente (b : Board) (hand : Nat) : List Move :=
  if inCheck b sente then [] else
  (undoSente b hand).filterMap fun (m, q) => if inCheck q gote then none else some m

def allKinds : List Kind :=
  [pawn, lance, knight, silver, gold, bishop, rook, king,
   proPawn, proLance, proKnight, proSilver, horse, dragon]

/-- 2七の後手玉が x から来たと仮定した盤。c は玉が2七で取った先手の駒 -/
def undoKing (b : Board) (x : Sq) (c : Option Kind) : Board :=
  put (put b 27 (c.map (sente, ·))) x (some (gote, king))

/-- 後手の最後の一手の候補: (玉の移動元, 玉が取った駒, その直前の先手の一手) -/
def lastGote (b : Board) (hand : Nat) : List (Sq × Option Kind × Move) :=
  (squares.filter fun x => b x == none && (reach b x gote king).contains 27).flatMap fun x =>
    (none :: allKinds.map some).flatMap fun c =>
      (lastSente (undoKing b x c) hand).map fun m => (x, c, m)

/-! ## 6. 局面の戻し方に見落としがないこと -/

/-- 利きの終点から逆向きに進めば、1マス先まで届く -/
theorem ray_extend {b : Board} {d : Dir} {s : Sq} (hs : onBoard s) :
    ∀ {n u v}, v ∈ ray b d n u → b v = none → d v = s → s ∈ ray b d (n + 1) u := by
  intro n
  induction n with
  | zero => intro u v h; simp [ray] at h
  | succ n ih =>
    intro u v h hv hd
    rw [ray] at h ⊢
    by_cases h1 : onBoard (d u) <;> simp only [h1, Bool.not_true, Bool.not_false, ite_true] at h ⊢
    · by_cases h2 : (b (d u)).isSome
      · simp [h2] at h; subst h; simp [hv] at h2
      · simp only [h2] at h ⊢
        rcases List.mem_cons.1 h with rfl | h
        · refine List.mem_cons_of_mem _ ?_
          simp [ray, hd, hs]
          split <;> simp
        · exact List.mem_cons_of_mem _ (ih h hv hd)
    · simp at h

theorem ray_reverse {b b' : Board} {d d' : Dir} (hb : ∀ u, b u = none → b' u = none)
    (hd : ∀ u, onBoard u → onBoard (d u) → d' (d u) = u) :
    ∀ {n s t}, onBoard s → t ∈ ray b d n s → s ∈ ray b' d' n t := by
  intro n
  induction n with
  | zero => intro s t _ h; simp [ray] at h
  | succ n ih =>
    intro s t hs h
    rw [ray] at h
    by_cases h1 : onBoard (d s) <;> simp only [h1, Bool.not_true, Bool.not_false, ite_true] at h
    · have base : s ∈ ray b' d' (n + 1) (d s) := by
        simp [ray, hd s hs h1, hs]; split <;> simp
      by_cases h2 : (b (d s)).isSome
      · simp [h2] at h; subst h; exact base
      · simp only [h2] at h
        rcases List.mem_cons.1 h with rfl | h
        · exact base
        · exact ray_extend hs (ih h1 h) (hb _ (by simpa using h2)) (hd s hs h1)
    · simp at h

/-- 方向 d の逆向きが d' であることを、全マスで確かめる -/
def undoes (d' d : Dir) : Bool := squares.all fun u => !onBoard (d u) || d' (d u) == u

theorem mem_squares {s : Sq} (h : onBoard s) : s ∈ squares := by
  have h' := h
  simp only [onBoard, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le h'.1.2), h⟩

theorem of_undoes {d' d : Dir} (h : undoes d' d) : ∀ u, onBoard u → onBoard (d u) → d' (d u) = u := by
  intro u hu hdu
  simpa [hdu] using List.all_eq_true.1 h u (mem_squares hu)

theorem dirs_reverse (k : Kind) :
    ((steps sente k).all fun d => (steps gote k).any (undoes · d)) &&
    ((slides sente k).all fun d => (slides gote k).any (undoes · d)) := by
  cases k <;> decide +kernel

/-- 先手の駒 k が s から t に利くなら、t に置いた後手の駒 k は s に利く -/
theorem reach_reverse {b b' : Board} (hb : ∀ u, b u = none → b' u = none) {s t : Sq} {k : Kind}
    (hs : onBoard s) (h : t ∈ reach b s sente k) : s ∈ reach b' t gote k := by
  have hd := dirs_reverse k
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hd
  simp only [reach, List.mem_filter, List.mem_append, List.mem_map, List.mem_flatMap] at h ⊢
  obtain ⟨h | h, ht⟩ := h
  · obtain ⟨d, hdm, rfl⟩ := h
    obtain ⟨d', hd'm, hu⟩ := hd.1 d hdm
    exact ⟨Or.inl ⟨d', hd'm, of_undoes hu s hs ht⟩, hs⟩
  · obtain ⟨d, hdm, hr⟩ := h
    obtain ⟨d', hd'm, hu⟩ := hd.2 d hdm
    exact ⟨Or.inr ⟨d', hd'm, ray_reverse hb (of_undoes hu) hs hr⟩, hs⟩

theorem onBoard_of_reach {b : Board} {s t : Sq} {c : Side} {k : Kind}
    (h : t ∈ reach b s c k) : onBoard t := (List.mem_filter.1 h).2

/-- 本物の先手の一手は、持駒がなければ必ず lastSente の候補に入る -/
theorem lastSente_complete {q r : State} (h : Step q r) (hq : NoCheck q)
    (hturn : r.turn = gote) (hhand : r.hand = 0) : ∃ m, m ∈ lastSente r.board 0 := by
  have mem : ∀ {b : Board} {m : Move}, inCheck b sente = false →
      inCheck q.board gote = false → (m, q.board) ∈ undoSente b 0 → m ∈ lastSente b 0 := by
    intro b m hb hq' hm
    simp only [lastSente, hb, Bool.false_eq_true, ite_false, List.mem_filterMap]
    exact ⟨(m, q.board), hm, by simp [hq']⟩
  cases h with
  | @drop t k hand ht hnone hk hu hh hsafe =>
    have hs : q.turn = sente := by cases hq' : q.turn <;> simp_all [Side.other]
    simp only [NoCheck, hs, Side.other] at hq
    simp only [hs] at hsafe ⊢
    refine ⟨⟨none, t, k, false⟩, mem hsafe hq ?_⟩
    have hback : put (put q.board t (some (sente, k))) t none = q.board := by
      funext u; by_cases hut : u = t <;> simp [put, hut, hnone]
    simp only [undoSente, List.mem_flatMap]
    refine ⟨t, mem_squares ht, ?_⟩
    have : put q.board t (some (sente, k)) t = some (sente, k) := by simp [put]
    simp [this, hk, hu, hback]
  | @move s t k k' hand hsb hsq hreach hown hkk hh hsafe =>
    have hs : q.turn = sente := by cases hq' : q.turn <;> simp_all [Side.other]
    simp only [NoCheck, hs, Side.other] at hq
    simp only [hs] at hsafe hsq hreach hown hh ⊢
    have htn : q.board t = none := by
      cases hc : q.board t with
      | none => rfl
      | some p => simp [hc] at hh; simp at hhand; omega
    have hst : s ≠ t := by intro e; subst e; simp [htn] at hsq
    refine ⟨⟨some s, t, k, false⟩, mem hsafe hq ?_⟩
    let b := put (put q.board s none) t (some (sente, k'))
    have hbt : b t = some (sente, k') := by simp [b, put]
    have hbs : b s = none := by simp [b, put, hst]
    have hback : put (put b t none) s (some (sente, k)) = q.board := by
      funext u
      by_cases hus : u = s
      · simp [put, hus, hsq]
      · by_cases hut : u = t <;> simp [b, put, hus, hut, htn, Ne.symm hst]
    have hrev : s ∈ reach (put b t none) t gote k := by
      refine reach_reverse ?_ hsb hreach
      intro u hu
      by_cases hut : u = t <;> by_cases hus : u = s <;> simp [b, put, hut, hus, hu]
    show (_, q.board) ∈ undoSente b 0
    simp only [undoSente, List.mem_flatMap]
    refine ⟨t, mem_squares (onBoard_of_reach hreach), ?_⟩
    simp only [hbt, List.mem_append, List.mem_flatMap]
    refine Or.inr ⟨k, ?_, s, hrev, ?_⟩
    · rcases hkk with rfl | hkk <;> simp [*]
    · simp [hbs, hback]

theorem mem_of_lookup {s : Sq} {p : Side × Kind} :
    ∀ {l : List (Sq × Side × Kind)}, l.lookup s = some p → (s, p) ∈ l
  | [], h => by simp at h
  | (a, v) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- 問題図の後手の駒は、2七の玉だけである -/
theorem gote_is_king {s : Sq} {k : Kind} (h : problem s = some (gote, k)) : s = 27 ∧ k = king := by
  simpa using mem_of_lookup h

theorem eq_gote : ∀ {c : Side}, sente = c.other → c = gote
  | gote, _ => rfl

/-- 不変条件を満たす局面から2手で先手番の問題図に着くなら、lastGote の候補は空ではない -/
theorem lastGote_complete {q r : State} (hq : NoCheck q)
    (h1 : Step q r) (h2 : Step r ⟨problem, 0, sente⟩) : lastGote problem 0 ≠ [] := by
  generalize hp : (⟨problem, 0, sente⟩ : State) = p at h2
  have hb : problem = p.board := congrArg State.board hp
  have hh' : 0 = p.hand := congrArg State.hand hp
  have ht' : sente = p.turn := congrArg State.turn hp
  clear hp
  cases h2 with
  | @drop t k hand ht hnone hk hu hh hsafe =>
    simp only at hb hh' ht'
    have hr : r.turn = gote := eq_gote ht'
    have := gote_is_king (s := t) (k := k) (by rw [hb]; simp [put, hr])
    exact absurd this.2 hk
  | @move s t k k' hand hsb hsq hreach hown hkk hh hsafe =>
    simp only at hb hh' ht'
    have hr : r.turn = gote := eq_gote ht'
    obtain ⟨rfl, rfl⟩ := gote_is_king (s := t) (k := k') (by rw [hb]; simp [put, hr])
    have hk : k = king := by rcases hkk with rfl | h <;> simp_all [unpromote]
    subst hk
    have hhand : r.hand = 0 := by simp [hr] at hh; omega
    obtain ⟨m, hm⟩ := lastSente_complete h1 hq hr hhand
    have hc : ∃ c : Option Kind, r.board 27 = c.map (sente, ·) ∨ s = 27 := by
      cases hc : r.board 27 with
      | none => exact ⟨none, Or.inl rfl⟩
      | some p =>
        obtain ⟨c, j⟩ := p
        cases c with
        | sente => exact ⟨some j, Or.inl rfl⟩
        | gote => exact absurd (hr ▸ hc) (hown j)
    obtain ⟨c, hc⟩ := hc
    have hboard : r.board = undoKing problem s c := by
      funext u
      by_cases hus : u = s
      · simp [undoKing, put, hus, hsq, hr]
      · by_cases hu : u = 27
        · have : r.board 27 = c.map (sente, ·) := hc.resolve_right (fun e => hus (hu.trans e.symm))
          subst hu; simp [undoKing, put, hus, this]
        · simp [undoKing, put, hus, hu, hb]
    refine List.ne_nil_of_mem (a := (s, c, m)) ?_
    · simp only [lastGote, List.mem_flatMap, List.mem_filter, List.mem_map]
      refine ⟨s, ⟨mem_squares hsb, ?_⟩, c, ?_, m, hboard ▸ hm, rfl⟩
      · have h27 : s ≠ 27 := by
          rintro rfl
          have : reach r.board 27 r.turn king = reach problem 27 gote king := by rw [hr]; rfl
          rw [this] at hreach
          exact absurd hreach (by decide)
        have hps : problem s = none := by rw [hb]; simp [put, h27]
        have : reach r.board s r.turn king = reach problem s gote king := by rw [hr]; rfl
        rw [this] at hreach
        simp [hps, hreach]
      · cases c with
        | none => simp
        | some j => cases j <;> simp [allKinds]

/-! ## 7. 手番の証明 -/

/-- 2手戻せる局面は1つもない -/
theorem candidates_empty : lastGote problem 0 = [] := by decide +kernel

/-- 問題図は初期局面ではない (9九の香がない) -/
theorem problem_ne_initial : (⟨problem, 0, sente⟩ : State) ≠ initial := by
  intro h
  have : problem 99 = initial.board 99 := congrArg (fun p : State => p.board 99) h
  exact absurd this (by decide)

/-- 初期局面から1手では着かない (1手指すと後手番になる) -/
theorem not_one_step : ¬ Step initial ⟨problem, 0, sente⟩ := by
  intro h
  generalize hg : (⟨problem, 0, sente⟩ : State) = g at h
  cases h <;> (injection hg with _ _ ht; simp [initial, Side.other] at ht)

/-- 初期局面から先手番の問題図にたどり着けるなら、2手戻した局面の候補は空ではない -/
theorem if_reached : Reachable initial Step ⟨problem, 0, sente⟩ → lastGote problem 0 ≠ [] := by
  intro h
  obtain ⟨q, r, hq, h1, h2⟩ := last_two h problem_ne_initial not_one_step
  exact lastGote_complete (noCheck_of_reachable hq) h1 h2

/-- 先手番の問題図には、初期局面からどう指しても到達できない -/
theorem sente_turn_unreachable : ¬ Reachable initial Step ⟨problem, 0, sente⟩ := by
  intro h
  have nonempty : lastGote problem 0 ≠ [] := if_reached h
  have empty : lastGote problem 0 = [] := candidates_empty
  exact nonempty empty

/-! ## 8. 条件を1つ外すと、先手番の候補が復活する -/

/-- 先手に持駒があれば、▲3七角 → 2六角 (駒を取る) △3六玉 → 2七玉 が残る -/
theorem needs_empty_hand :
    (36, none, ⟨some 37, 26, bishop, true⟩) ∈ lastGote problem 1 := by decide +kernel

/-- 3九香がなければ、▲3八香打 △3六玉 → 2七玉 が残る -/
theorem needs_lance39 :
    (36, none, ⟨none, 38, lance, false⟩) ∈ lastGote (put problem 39 none) 0 := by decide +kernel

/-! ## 9. 駒打ちの取り消しを省くと候補が消える局面 -/

/-- 後手玉が3六、先手玉が9九にいて、先手が▲3九香と打った盤 -/
def lanceDrop : Board := ofList [(36, gote, king), (99, sente, king), (39, sente, lance)]

/-- 直前の一手は▲3九香打しかない。undoSente で駒打ちを省くと、この候補が消える -/
theorem lanceDrop_found : lastSente lanceDrop 0 = [⟨none, 39, lance, false⟩] := by decide +kernel

#print axioms sente_turn_unreachable
