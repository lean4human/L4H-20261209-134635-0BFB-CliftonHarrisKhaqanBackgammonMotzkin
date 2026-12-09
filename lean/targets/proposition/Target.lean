import Mathlib

def backgammonMoveToVacancy (car : Nat) : List Nat → List Nat
  | [] => []
  | spot :: spots =>
    if spot = 0 then car :: spots else spot :: backgammonMoveToVacancy car spots

def backgammonParkAt (car preferred : Nat) (lot : List Nat) : List Nat :=
  let index := preferred - 1
  match lot.drop index with
  | [] => lot
  | displaced :: rest =>
    let parked := lot.take index ++ (car :: rest)
    if displaced = 0 then parked else backgammonMoveToVacancy displaced parked

def backgammonOutcome (word : List Nat) : List Nat :=
  (word.zipIdx 1).foldl (fun lot (preferred, car) => backgammonParkAt car preferred lot)
    (List.replicate word.length 0)

def backgammonPreferenceWords (choices : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | length + 1 =>
    let shorter := backgammonPreferenceWords choices length
    choices.flatMap (fun spot => shorter.map (fun word => spot :: word))

def outcomeWords (outcome : List Nat) : List (List Nat) :=
  (backgammonPreferenceWords ((List.range outcome.length).map Nat.succ) outcome.length).filter
    (fun word => backgammonOutcome word == outcome)

def reverseOutcome (n : Nat) : List Nat :=
  ((List.range n).map Nat.succ).reverse

def withIncreasingPrefix (k : Nat) (suffix : List Nat) : List Nat :=
  (List.range k).map Nat.succ ++ suffix.map (fun car => k + car)

def backgammonMotzkinWalksFrom : Nat → Nat → List (List Int)
  | 0, height => if height = 0 then [[]] else []
  | steps + 1, height =>
    let level := (backgammonMotzkinWalksFrom steps height).map (fun walk => 0 :: walk)
    let up := (backgammonMotzkinWalksFrom steps (height + 1)).map (fun walk => 1 :: walk)
    let down := match height with
      | 0 => []
      | lower + 1 =>
        (backgammonMotzkinWalksFrom steps lower).map (fun walk => (-1) :: walk)
    level ++ up ++ down

def motzkinWalks (n : Nat) : List (List Int) :=
  backgammonMotzkinWalksFrom n 0

def backgammonCatalan (n : Nat) : Nat :=
  Nat.choose (2 * n) n / (n + 1)

def backgammonCoefficientRows : Nat → List (Nat → Int)
  | 0 => [fun degree => if degree = 0 then 1 else 0]
  | k + 1 =>
    let previous := backgammonCoefficientRows k
    let next : Nat → Int := fun
      | 0 => 0
      | degree + 1 =>
        let shifted := match degree with
          | 0 => 0
          | j + 1 => (previous.headD (fun _ => 0)) j
        shifted - ((previous.zipIdx 0).map
          (fun (coeff, i) => (backgammonCatalan i : Int) * coeff degree)).sum
    next :: previous

def signedCoefficients (k : Nat) : List Int :=
  let coeff := (backgammonCoefficientRows k).headD (fun _ => 0)
  (List.range (2 * k + 1)).map coeff

def wishpool_target_prop : Prop :=
  ∀ (n k : Nat), k < n →
    ((outcomeWords (withIncreasingPrefix k (reverseOutcome (n - k)))).length : Int) =
      (((signedCoefficients k).zipIdx (n - k)).map
        (fun (a, j) => a * ((motzkinWalks j).length : Int))).sum
