-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Combinatorics.Parking.BackgammonMotzkinPaths

open BackgammonIncreasingPrefix (Board firstVacancy arrive parkFrom emptyBoard)
open BackgammonMotzkinPaths (Step trace liftCatalan liftCatalan_spec)
open scoped BigOperators

-- Match the two parking simulators on legal preference words.
private def boardLabels (board : Board) : List Nat :=
  board.map (fun slot => slot.getD 0)

private theorem some_mem_of_slot {board : Board} {index : Nat} {slot : Option Nat}
    (atIndex : board[index]? = some slot) : slot ∈ board :=
  List.mem_iff_getElem?.mpr ⟨index, atIndex⟩

private theorem board_set_nonzero {board : Board} (valid : some 0 ∉ board)
    (car index : Nat) (positive : car ≠ 0) :
    some 0 ∉ board.set index (some car) := by
  intro member
  rcases List.mem_or_eq_of_mem_set member with old | added
  · exact valid old
  · exact positive (Option.some.inj added).symm

private theorem moveToVacancy_labels (board : Board) (car : Nat) (valid : some 0 ∉ board) :
    backgammonMoveToVacancy car (boardLabels board) =
      boardLabels (match firstVacancy board with
        | none => board
        | some index => board.set index (some car)) := by
  induction board with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | none => rfl
    | some label =>
      have labelNonzero : label ≠ 0 := by
        intro zero
        subst label
        exact valid List.mem_cons_self
      have restValid : some 0 ∉ rest := fun h => valid (List.mem_cons_of_mem _ h)
      have update := ih restValid
      cases vacant : firstVacancy rest <;>
        simp [boardLabels, backgammonMoveToVacancy, firstVacancy, vacant, labelNonzero] at update ⊢ <;>
        exact update

private theorem vacancy_of_set_occupied (board : Board) (index old car : Nat)
    (occupied : board[index]? = some (some old)) :
    firstVacancy (board.set index (some car)) = firstVacancy board := by
  induction board generalizing index with
  | nil => simp at occupied
  | cons slot rest ih =>
    cases index with
    | zero =>
      have eq : slot = some old := Option.some.inj occupied
      subst slot
      rfl
    | succ index =>
      have eq := ih index (by simpa only [List.getElem?_cons_succ] using occupied)
      cases slot <;> simp [firstVacancy, eq]

private theorem arrive_labels (board : Board) (index car : Nat)
    (valid : some 0 ∉ board) (positive : car ≠ 0)
    (room : (firstVacancy board).isSome) :
    backgammonParkAt car (index + 1) (boardLabels board) =
      boardLabels (arrive board index car) := by
  have drop : (boardLabels board).drop index =
      ((boardLabels board)[index]?).toList ++ (boardLabels board).drop (index + 1) :=
    List.drop_eq_getElem?_toList_append
  have get : (boardLabels board)[index]? =
      board[index]?.map (fun slot => slot.getD 0) := List.getElem?_map
  have setLabels : boardLabels (board.set index (some car)) =
      (boardLabels board).set index car := by simp [boardLabels]
  unfold backgammonParkAt
  simp only [Nat.add_sub_cancel]
  rw [drop, get]
  cases slotAt : board[index]? with
  | none =>
    simp only [Option.map_none, Option.toList_none, List.nil_append]
    have outside : index ≥ board.length := by
      by_contra inside
      rw [List.getElem?_eq_getElem (by omega)] at slotAt
      contradiction
    have emptyDrop : (boardLabels board).drop (index + 1) = [] := by
      apply List.drop_eq_nil_of_le
      simpa [boardLabels] using (show board.length ≤ index + 1 by omega)
    simp [emptyDrop, arrive, slotAt]
  | some slot =>
    have inside : index < (boardLabels board).length := by
      rw [boardLabels, List.length_map]
      exact (List.getElem?_eq_some_iff.mp slotAt).1
    have replacement : (boardLabels board).take index ++
        car :: (boardLabels board).drop (index + 1) =
        boardLabels (board.set index (some car)) := by
      rw [setLabels, List.set_eq_take_append_cons_drop, if_pos inside]
    cases slot with
    | none =>
      simpa [arrive, slotAt, replacement]
    | some old =>
      have oldNonzero : old ≠ 0 := by
        intro zero
        subst old
        exact valid (some_mem_of_slot slotAt)
      simp only [Option.map_some, Option.getD_some, Option.toList_some, List.singleton_append,
        if_neg oldNonzero, replacement]
      rw [moveToVacancy_labels _ _ (board_set_nonzero valid car index positive),
        vacancy_of_set_occupied board index old car slotAt]
      cases vacant : firstVacancy board with
      | none => simp [vacant] at room
      | some vacancy => simp [arrive, slotAt, vacant]

private theorem arrive_nonzero (board : Board) (index car : Nat)
    (valid : some 0 ∉ board) (positive : car ≠ 0) :
    some 0 ∉ arrive board index car := by
  unfold arrive
  cases slotAt : board[index]? with
  | none => exact valid
  | some slot =>
    cases slot with
    | none => exact board_set_nonzero valid car index positive
    | some old =>
      cases firstVacancy board with
      | none => exact valid
      | some vacancy =>
        apply board_set_nonzero (board_set_nonzero valid car index positive)
        intro zero
        subst old
        exact valid (some_mem_of_slot slotAt)

private theorem vacancy_count_pos (board : Board) (h : 0 < BackgammonIncreasingPrefix.vacancies board) :
    (firstVacancy board).isSome := by
  induction board with
  | nil => simp [BackgammonIncreasingPrefix.vacancies] at h
  | cons slot rest ih =>
    cases slot with
    | none => rfl
    | some car =>
      have pos : 0 < BackgammonIncreasingPrefix.vacancies rest := by
        simpa [BackgammonIncreasingPrefix.vacancies, List.countP_cons] using h
      have vacancy := ih pos
      cases eq : firstVacancy rest <;> simp [firstVacancy, eq] at vacancy ⊢

private theorem arrive_length_and_vacancies (board : Board) (index car : Nat)
    (inside : index < board.length)
    (room : 0 < BackgammonIncreasingPrefix.vacancies board) :
    (arrive board index car).length = board.length ∧
      BackgammonIncreasingPrefix.vacancies (arrive board index car) =
        BackgammonIncreasingPrefix.vacancies board - 1 := by
  have oldAt := List.getElem?_eq_getElem inside
  cases old : board[index] with
  | none =>
    simp [arrive, oldAt, old, BackgammonIncreasingPrefix.vacancies, List.countP_set inside]
  | some label =>
    cases vacant : firstVacancy board with
    | none =>
      have someVacancy := vacancy_count_pos board room
      simp [vacant] at someVacancy
    | some vacancy =>
      have slot := (BackgammonIncreasingPrefix.firstVacancy_spec board vacancy).mp vacant
      have vacantBound : vacancy < board.length := (List.getElem?_eq_some_iff.mp slot.1).1
      have vacantAt : board[vacancy] = none := by
        simpa [List.getElem?_eq_getElem vacantBound] using slot.1
      have distinct : index ≠ vacancy := by
        intro equal
        subst vacancy
        rw [old] at vacantAt
        contradiction
      have insideSet : vacancy < (board.set index (some car)).length := by simpa
      have vacantAfter : (board.set index (some car))[vacancy] = none := by
        simpa [List.getElem_set_ne distinct] using vacantAt
      simp [arrive, oldAt, old, vacant, BackgammonIncreasingPrefix.vacancies,
        List.countP_set insideSet, List.countP_set inside, vacantAfter]

private theorem parkFrom_labels (word : List Nat) (board : Board) (car : Nat)
    (valid : some 0 ∉ board) (positive : 0 < car)
    (room : word.length ≤ BackgammonIncreasingPrefix.vacancies board)
    (preferences : ∀ p ∈ word, 1 ≤ p ∧ p ≤ board.length) :
    (word.zipIdx car).foldl (fun lot (p, i) => backgammonParkAt i p lot) (boardLabels board) =
      boardLabels (parkFrom board car word) := by
  induction word generalizing board car with
  | nil => rfl
  | cons p rest ih =>
    have bounds := preferences p List.mem_cons_self
    have indexBound : p - 1 < board.length := by omega
    have roomPos : 0 < BackgammonIncreasingPrefix.vacancies board := by
      simp only [List.length_cons] at room
      omega
    have h := arrive_length_and_vacancies board (p - 1) car indexBound roomPos
    have arrival := arrive_labels board (p - 1) car valid (by omega)
      (vacancy_count_pos board roomPos)
    rw [show p - 1 + 1 = p by omega] at arrival
    simp only [List.zipIdx_cons, List.foldl_cons, parkFrom, arrival]
    apply ih
    · exact arrive_nonzero board (p - 1) car valid (by omega)
    · omega
    · rw [h.2]
      simp only [List.length_cons] at room
      omega
    · intro q member
      simpa only [h.1] using preferences q (List.mem_cons_of_mem p member)

private theorem outcome_eq (word : List Nat) (valid : BackgammonIncreasingPrefix.Valid word) :
    backgammonOutcome word = BackgammonIncreasingPrefix.backgammonOutcome word := by
  have h := parkFrom_labels word (emptyBoard word.length) 1
    (by simp [emptyBoard]) (by decide)
    (by simp [emptyBoard, BackgammonIncreasingPrefix.vacancies, List.countP_replicate])
    (by simpa only [emptyBoard, List.length_replicate, BackgammonIncreasingPrefix.Valid] using valid)
  simpa [backgammonOutcome, BackgammonIncreasingPrefix.backgammonOutcome, boardLabels, emptyBoard]
    using h

private theorem oneBasedRange (n : Nat) :
    (List.range n).map Nat.succ = List.range' 1 n := by
  rw [List.range'_eq_map_range]
  exact List.map_congr_left (fun i _ => Nat.add_comm i 1)

private theorem preferenceWords_eq (spots length : Nat) :
    backgammonPreferenceWords ((List.range spots).map Nat.succ) length =
      BackgammonIncreasingPrefix.preferenceWords spots length := by
  rw [oneBasedRange]
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [backgammonPreferenceWords, BackgammonIncreasingPrefix.preferenceWords, ih]

private theorem preferenceWords_valid (spots length : Nat) (word : List Nat)
    (member : word ∈ BackgammonIncreasingPrefix.preferenceWords spots length) :
    word.length = length ∧ ∀ p ∈ word, 1 ≤ p ∧ p ≤ spots := by
  induction length generalizing word with
  | zero =>
    have eq : word = [] := by simpa [BackgammonIncreasingPrefix.preferenceWords] using member
    subst word
    simp
  | succ length ih =>
    simp only [BackgammonIncreasingPrefix.preferenceWords, List.mem_flatMap, List.mem_map] at member
    obtain ⟨p, hp, tail, ht, rfl⟩ := member
    obtain ⟨i, hi, eq⟩ := List.mem_range'.mp hp
    obtain ⟨len, bounds⟩ := ih tail ht
    constructor
    · simp [len]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [Nat.mul_one, Nat.one_mul] at eq
        omega
      · exact bounds q hq

private theorem outcomeWords_eq (outcome : List Nat) :
    outcomeWords outcome = BackgammonIncreasingPrefix.outcomeWords outcome := by
  unfold outcomeWords BackgammonIncreasingPrefix.outcomeWords
  rw [preferenceWords_eq]
  apply List.filter_congr
  intro word member
  obtain ⟨len, bounds⟩ := preferenceWords_valid _ _ word member
  rw [outcome_eq word (by simpa only [BackgammonIncreasingPrefix.Valid, len] using bounds)]

private theorem prefixedOutcome_eq (k m : Nat) :
    withIncreasingPrefix k (reverseOutcome m) =
      BackgammonIncreasingPrefix.withIncreasingPrefix k
        (BackgammonIncreasingPrefix.reverseOutcome m) := by
  rw [BackgammonIncreasingPrefix.withIncreasingPrefix_eq]
  simp [withIncreasingPrefix, reverseOutcome, BackgammonIncreasingPrefix.reverseOutcome, oneBasedRange]

-- The two Motzkin enumerations have the same elements, each occurring once.
private def stepLabel : Step → Int
  | .horizontal => 0
  | .up => 1
  | .down => -1

private theorem stepLabel_injective : Function.Injective stepLabel := by
  intro a b eq
  cases a <;> cases b <;> first | rfl | norm_num [stepLabel] at eq

private theorem stepWord_injective : Function.Injective (List.map stepLabel) := by
  intro a
  induction a with
  | nil =>
    intro b eq
    cases b <;> simp_all
  | cons step rest ih =>
    intro b eq
    cases b with
    | nil => simp at eq
    | cons first tail =>
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [stepLabel_injective eq.1, ih eq.2]

private theorem disjoint_labeled_walks (label other : Int) (different : label ≠ other)
    (xs ys : List (List Int)) :
    ∀ a ∈ xs.map (label :: ·), ∀ b ∈ ys.map (other :: ·), a ≠ b := by
  intro a ha b hb eq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact different (List.cons.inj eq).1

private theorem labeled_walks_nodup (label : Int) {xs : List (List Int)} (unique : xs.Nodup) :
    (xs.map (label :: ·)).Nodup := by
  refine List.Nodup.map ?_ unique
  intro a b eq
  exact (List.cons.inj eq).2

private theorem walksFrom_nodup (n height : Nat) :
    (backgammonMotzkinWalksFrom n height).Nodup := by
  induction n generalizing height with
  | zero =>
    by_cases h : height = 0 <;> simp [backgammonMotzkinWalksFrom, h]
  | succ n ih =>
    cases height with
    | zero =>
      simp only [backgammonMotzkinWalksFrom, List.append_nil, List.nodup_append]
      exact ⟨labeled_walks_nodup 0 (ih 0), labeled_walks_nodup 1 (ih 1),
        disjoint_labeled_walks 0 1 (by decide) _ _⟩
    | succ height =>
      simp only [backgammonMotzkinWalksFrom, List.nodup_append]
      refine ⟨⟨labeled_walks_nodup 0 (ih _), labeled_walks_nodup 1 (ih _),
        disjoint_labeled_walks 0 1 (by decide) _ _⟩, labeled_walks_nodup (-1) (ih _), ?_⟩
      intro a ha b hb
      rcases List.mem_append.mp ha with level | up
      · exact disjoint_labeled_walks 0 (-1) (by decide) _ _ a level b hb
      · exact disjoint_labeled_walks 1 (-1) (by decide) _ _ a up b hb

private def stepHeight (step : Step) (height : Nat) : Option Nat :=
  match step, height with
  | .horizontal, h => some h
  | .up, h => some (h + 1)
  | .down, 0 => none
  | .down, h + 1 => some h

private theorem trace_cons_height (step : Step) (word : List Step) (height : Nat) :
    (∃ r, trace (step :: word) height = some (0, r)) ↔
      ∃ next, stepHeight step height = some next ∧ ∃ r, trace word next = some (0, r) := by
  have scan : trace (step :: word) height =
      (do
        let next ← stepHeight step height
        let (finish, visits) ← trace word next
        return (finish, (if next = 0 then 1 else 0) + visits)) := by
    cases step <;> cases height <;> rfl
  rw [scan]
  cases h : stepHeight step height with
  | none => simp
  | some next =>
    cases t : trace word next with
    | none => simp [t]
    | some result =>
      obtain ⟨finish, visits⟩ := result
      by_cases finishZero : finish = 0 <;> simp [t, finishZero]

private theorem mem_labeled_walks (label : Int) (xs : List (List Int)) (word : List Int) :
    word ∈ xs.map (label :: ·) ↔ ∃ tail ∈ xs, word = label :: tail := by
  rw [List.mem_map]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

private theorem mem_walksFrom (n height : Nat) (word : List Int) :
    word ∈ backgammonMotzkinWalksFrom n height ↔
      ∃ steps : List Step, steps.map stepLabel = word ∧ steps.length = n ∧
        ∃ r, trace steps height = some (0, r) := by
  induction n generalizing height word with
  | zero =>
    constructor
    · intro member
      by_cases h : height = 0
      · have eq : word = [] := by simpa [backgammonMotzkinWalksFrom, h] using member
        subst word
        exact ⟨[], rfl, rfl, 0, by simp [trace, h]⟩
      · simp [backgammonMotzkinWalksFrom, h] at member
    · rintro ⟨steps, rfl, len, closed⟩
      have eq := List.length_eq_zero_iff.mp len
      subst steps
      obtain ⟨rank, scan⟩ := closed
      have h : height = 0 := congrArg Prod.fst (Option.some.inj scan)
      simp [backgammonMotzkinWalksFrom, h]
  | succ n ih =>
    constructor
    · intro member
      have appendStep (step : Step) (next : Nat)
          (legal : stepHeight step height = some next)
          (h : word ∈ (backgammonMotzkinWalksFrom n next).map (stepLabel step :: ·)) :
          ∃ steps : List Step, steps.map stepLabel = word ∧ steps.length = n + 1 ∧
            ∃ r, trace steps height = some (0, r) := by
        obtain ⟨tail, mem, rfl⟩ := (mem_labeled_walks _ _ _).mp h
        obtain ⟨steps, labels, len, closed⟩ := (ih next tail).mp mem
        exact ⟨step :: steps, by simp [labels], by simp [len],
          (trace_cons_height _ _ _).mpr ⟨next, legal, closed⟩⟩
      simp only [backgammonMotzkinWalksFrom, List.mem_append] at member
      rcases member with (level | up) | down
      · exact appendStep .horizontal height rfl level
      · exact appendStep .up (height + 1) rfl up
      · cases height with
        | zero => simp at down
        | succ height => exact appendStep .down height rfl down
    · rintro ⟨steps, rfl, len, closed⟩
      cases steps with
      | nil => simp at len
      | cons step rest =>
        have restLen : rest.length = n := Nat.succ.inj len
        obtain ⟨next, legal, valid⟩ := (trace_cons_height _ _ _).mp closed
        have mem := (ih next (rest.map stepLabel)).mpr ⟨rest, rfl, restLen, valid⟩
        have labeled : stepLabel step :: rest.map stepLabel ∈
            (backgammonMotzkinWalksFrom n next).map (stepLabel step :: ·) :=
          List.mem_map.mpr ⟨rest.map stepLabel, mem, rfl⟩
        simp only [backgammonMotzkinWalksFrom, List.mem_append, List.map_cons]
        cases step with
        | horizontal =>
          have eq : height = next := Option.some.inj legal
          subst next
          exact Or.inl (Or.inl labeled)
        | up =>
          have eq : height + 1 = next := Option.some.inj legal
          subst next
          exact Or.inl (Or.inr labeled)
        | down =>
          cases height with
          | zero => simp [stepHeight] at legal
          | succ height =>
            have eq : height = next := Option.some.inj legal
            subst next
            exact Or.inr labeled

private theorem motzkin_length_eq (n : Nat) :
    (motzkinWalks n).length = (BackgammonMotzkinPaths.motzkinWalks n).length := by
  have same : (motzkinWalks n).Perm
      ((BackgammonMotzkinPaths.motzkinWalks n).map (List.map stepLabel)) := by
    apply (List.perm_ext_iff_of_nodup (walksFrom_nodup n 0)
      (List.Nodup.map stepWord_injective (BackgammonMotzkinPaths.motzkinWalks_nodup n))).mpr
    intro word
    simp only [motzkinWalks, mem_walksFrom, List.mem_map,
      BackgammonMotzkinPaths.mem_motzkinWalks]
    exact exists_congr (fun _ => and_comm)
  simpa using same.length_eq

-- Identify the coefficient rows by the common Catalan convolution.
private theorem sum_finRange_nat {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

private theorem catalan_eq_lift (k : Nat) : backgammonCatalan k = liftCatalan k := by
  have binomial (n : Nat) : backgammonCatalan n = catalan n := by
    simpa only [backgammonCatalan, Nat.centralBinom_eq_two_mul_choose] using
      (catalan_eq_centralBinom_div n).symm
  simp only [binomial]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rw [catalan_zero, liftCatalan_spec.1]
    | succ k =>
      rw [catalan_succ, liftCatalan_spec.2 k, sum_finRange_nat]
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      rw [ih i.val hi, ih (k - i.val) (by omega)]

-- Same structural recursion as the pinned module's private list subtraction.
private def subtractPadded : List Int → List Int → List Int
  | [], right => right.map Neg.neg
  | left, [] => left
  | a :: as, b :: bs => (a - b) :: subtractPadded as bs

private theorem getD_map_zero (f : Int → Int) (zero : f 0 = 0) (xs : List Int) (i : Nat) :
    (xs.map f).getD i 0 = f (xs.getD i 0) := by
  simpa only [zero] using (List.getD_map xs 0 (n := i) f)

private theorem getD_scale (a : Int) (xs : List Int) (i : Nat) :
    (xs.map (a * ·)).getD i 0 = a * xs.getD i 0 :=
  getD_map_zero (a * ·) (Int.mul_zero a) xs i

private theorem subtractPadded_getD (xs ys : List Int) (i : Nat) :
    (subtractPadded xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil =>
    rw [subtractPadded, getD_map_zero Neg.neg (by decide)] <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [subtractPadded]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

private theorem fold_subtractPadded_getD {α : Type} (indices : List α)
    (coeffs : α → List Int) (base : List Int) (degree : Nat) :
    (indices.foldr (fun i acc => subtractPadded acc (coeffs i)) base).getD degree 0 =
      base.getD degree 0 - (indices.map (fun i => (coeffs i).getD degree 0)).sum := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldr_cons, subtractPadded_getD, ih, List.map_cons, List.sum_cons]
    omega

private def pinnedCoefficient (k degree : Nat) : Int :=
  (BackgammonMotzkinPaths.signedCoefficients k).getD degree 0

private theorem pinnedCoefficient_succ (k degree : Nat) :
    pinnedCoefficient (k + 1) (degree + 1) =
      (0 :: BackgammonMotzkinPaths.signedCoefficients k).getD degree 0 -
        ((List.finRange (k + 1)).map (fun i =>
          (liftCatalan i.val : Int) * pinnedCoefficient (k - i.val) degree)).sum := by
  unfold pinnedCoefficient
  conv => lhs; rw [BackgammonMotzkinPaths.signedCoefficients]
  rw [List.getD_cons_succ]
  refine Eq.trans (b :=
    ((List.finRange (k + 1)).foldr
      (fun i acc => subtractPadded acc
        ((BackgammonMotzkinPaths.signedCoefficients (k - i.val)).map ((liftCatalan i.val : Int) * ·)))
      (0 :: BackgammonMotzkinPaths.signedCoefficients k)).getD degree 0) ?_ ?_
  · apply congrArg (fun coefficients : List Int => coefficients.getD degree 0)
    apply congrArg (fun step : Fin (k + 1) → List Int → List Int =>
      (List.finRange (k + 1)).foldr step (0 :: BackgammonMotzkinPaths.signedCoefficients k))
    funext i acc
    generalize (BackgammonMotzkinPaths.signedCoefficients (k - i.val)).map
      ((liftCatalan i.val : Int) * ·) = coeffs
    induction acc generalizing coeffs with
    | nil => rfl
    | cons a acc ih =>
      cases coeffs with
      | nil => rfl
      | cons b coeffs => exact congrArg ((a - b) :: ·) (ih coeffs)
  · rw [fold_subtractPadded_getD]
    simp only [getD_scale]

private def pinnedCoefficientRows (k : Nat) : List (Nat → Int) :=
  (List.finRange (k + 1)).map (fun i => pinnedCoefficient (k - i.val))

private theorem pinnedCoefficientRows_cons (k : Nat) :
    pinnedCoefficientRows (k + 1) = pinnedCoefficient (k + 1) :: pinnedCoefficientRows k := by
  unfold pinnedCoefficientRows
  rw [List.finRange_succ, List.map_cons, List.map_map]
  simp only [Fin.val_zero, Nat.sub_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  change pinnedCoefficient (k + 1 - (i.val + 1)) = pinnedCoefficient (k - i.val)
  rw [show k + 1 - (i.val + 1) = k - i.val by omega]

private theorem pinnedCoefficientRows_head (k : Nat) :
    (pinnedCoefficientRows k).headD (fun _ => 0) = pinnedCoefficient k := by
  unfold pinnedCoefficientRows
  rw [List.finRange_succ] <;> rfl

private theorem zipIdx_finRange_map {α : Type} {n : Nat} (f : Fin n → α) :
    ((List.finRange n).map f).zipIdx 0 = (List.finRange n).map (fun i => (f i, i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp [List.getElem_finRange]

private theorem coefficientRows_eq (k : Nat) :
    backgammonCoefficientRows k = pinnedCoefficientRows k := by
  induction k with
  | zero =>
    have first : (List.finRange 1).map (fun i => pinnedCoefficient (0 - i.val)) =
        [pinnedCoefficient 0] := by
      rw [List.finRange_succ, List.finRange_zero] <;> rfl
    rw [backgammonCoefficientRows, pinnedCoefficientRows, first]
    congr 1
    funext degree
    cases degree <;> simp [pinnedCoefficient, BackgammonMotzkinPaths.signedCoefficients]
  | succ k ih =>
    rw [backgammonCoefficientRows, ih, pinnedCoefficientRows_cons]
    congr 1
    funext degree
    cases degree with
    | zero => simp [pinnedCoefficient, BackgammonMotzkinPaths.signedCoefficients]
    | succ degree =>
      rw [pinnedCoefficient_succ]
      have zip : (pinnedCoefficientRows k).zipIdx 0 =
          (List.finRange (k + 1)).map (fun i => (pinnedCoefficient (k - i.val), i.val)) :=
        zipIdx_finRange_map _
      simp only [pinnedCoefficientRows_head, zip, List.map_map, Function.comp_def, catalan_eq_lift]
      cases degree <;> rfl

private theorem signedCoefficients_eq (k : Nat) :
    signedCoefficients k = BackgammonMotzkinPaths.signedCoefficients k := by
  unfold signedCoefficients
  rw [coefficientRows_eq, pinnedCoefficientRows_head]
  have size := (BackgammonMotzkinPaths.signedCoefficients_shape k).1
  apply List.ext_getElem
  · simpa using size.symm
  · intro i left right
    rw [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ right

theorem wishpool_solution : wishpool_target_prop := by
  intro n k bound
  rw [prefixedOutcome_eq, outcomeWords_eq, signedCoefficients_eq]
  simpa only [motzkin_length_eq] using
    BackgammonMotzkinPaths.increasingPrefix_count_eq_signed_motzkin n k (Nat.le_of_lt bound)
