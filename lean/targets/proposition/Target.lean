import Mathlib

open scoped BigOperators

/-- Qubit Pauli strings with a unit-modulus scalar. -/
def AndersonWeippertQubitControl.pauli (n : ℕ) :
    Set (Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :=
  {P | ∃ (c : ℂ) (a b : Fin n → ZMod 2), ‖c‖ = 1 ∧
    P = c • ((fun i j => ∏ t : Fin n,
      if i t = j t + a t then (-1 : ℂ) ^ (b t * j t).val else 0) :
        Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)}

/-- Level one is the Pauli group. -/
def AndersonWeippertQubitControl.cliffordHierarchy (n : ℕ) :
    ℕ → Set (Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
  | 0 => ∅
  | 1 => AndersonWeippertQubitControl.pauli n
  | k + 2 => {V | V ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ ∧
      ∀ P ∈ AndersonWeippertQubitControl.pauli n,
        V * P * star V ∈ AndersonWeippertQubitControl.cliffordHierarchy n (k + 1)}

/-- The leftmost qubit applies the target gate on its one block. -/
def AndersonWeippertQubitControl.controlled {n : ℕ}
    (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    Matrix (Fin (n + 1) → ZMod 2) (Fin (n + 1) → ZMod 2) ℂ :=
  fun i j => if i 0 = j 0 then
      (if i 0 = 1 then U (Fin.tail i) (Fin.tail j)
        else (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (Fin.tail i) (Fin.tail j))
    else 0

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ),
    U ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ →
    (∃ k : ℕ, U ∈ AndersonWeippertQubitControl.cliffordHierarchy n k) →
    (∃ m : ℕ, orderOf U = 2 ^ m) →
    ∃ l : ℕ, AndersonWeippertQubitControl.controlled U ∈
      AndersonWeippertQubitControl.cliffordHierarchy (n + 1) l
