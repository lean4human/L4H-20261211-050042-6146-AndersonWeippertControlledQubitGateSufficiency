import Target

open scoped BigOperators

private abbrev AWBits (n : ℕ) := Fin n → ZMod 2
private abbrev AWMatrix (n : ℕ) (R : Type) := Matrix (AWBits n) (AWBits n) R

/- Exact coefficients in ℚ[h,i], with h² = 1/2 and i² = -1. -/
private abbrev AWReal := QuadraticAlgebra ℚ (1 / 2) 0
private abbrev AWRing := QuadraticAlgebra AWReal (-1) 0

private noncomputable def awRealRoot : ℝ := Real.sqrt (1 / 2)

private theorem awRealRoot_sq : awRealRoot ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private noncomputable def awRealMap : AWReal →+* ℂ :=
  (QuadraticAlgebra.lift
    (a := (1 / 2 : ℚ)) (b := (0 : ℚ))
    ⟨(awRealRoot : ℂ), by
      have hs := congrArg Complex.ofReal awRealRoot_sq
      simpa [pow_two, Algebra.smul_def] using hs⟩).toRingHom

private theorem awRealMap_fixed (x : AWReal) : star (awRealMap x) = awRealMap x := by
  simp [awRealMap, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

private noncomputable def awComplexMap : AWRing →+* ℂ :=
  letI := awRealMap.toAlgebra
  (QuadraticAlgebra.lift (a := (-1 : AWReal)) (b := (0 : AWReal))
    ⟨Complex.I, by
      rw [Complex.I_mul_I]
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩).toRingHom

private theorem awComplex_apply (x : AWRing) :
    awComplexMap x = awRealMap x.re + awRealMap x.im * Complex.I := by
  simp [awComplexMap, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]

private theorem awComplex_star (x : AWRing) :
    awComplexMap (star x) = star (awComplexMap x) := by
  simp [awComplex_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
    awRealMap_fixed]

private noncomputable def awLift {n : ℕ} (M : AWMatrix n AWRing) : AWMatrix n ℂ :=
  awComplexMap.mapMatrix M

private theorem awLift_entry {n : ℕ} (M : AWMatrix n AWRing) (i j : AWBits n) :
    awLift M i j = awComplexMap (M i j) := rfl

private theorem awLift_star {n : ℕ} (M : AWMatrix n AWRing) :
    awLift (star M) = star (awLift M) := by
  apply Matrix.ext
  intro i j
  simp only [awLift_entry, Matrix.star_apply, awComplex_star]

private theorem awLift_mul {n : ℕ} (M N : AWMatrix n AWRing) :
    awLift (M * N) = awLift M * awLift N :=
  map_mul awComplexMap.mapMatrix M N

private theorem awLift_pow {n : ℕ} (M : AWMatrix n AWRing) (m : ℕ) :
    awLift (M ^ m) = awLift M ^ m :=
  map_pow awComplexMap.mapMatrix M m

private theorem awLift_one {n : ℕ} : awLift (1 : AWMatrix n AWRing) = 1 :=
  map_one awComplexMap.mapMatrix

private def awBitPauli {R : Type} [CommRing R] {n : ℕ}
    (a b : AWBits n) : AWMatrix n R :=
  fun i j => ∏ t : Fin n, if i t = j t + a t then (-1 : R) ^ (b t * j t).val else 0

private theorem awLift_pauli {n : ℕ} (a b : AWBits n) :
    awLift (awBitPauli a b) = awBitPauli a b := by
  apply Matrix.ext
  intro i j
  simp only [awLift_entry, awBitPauli, map_prod]
  congr 1
  funext t
  split <;> simp_all

private theorem awPauli_mem {n : ℕ} (a b : AWBits n) :
    awBitPauli (R := ℂ) a b ∈ AndersonWeippertQubitControl.pauli n :=
  ⟨1, a, b, norm_one, (one_smul ℂ _).symm⟩

private theorem awPauli_phase {n : ℕ} {M : AWMatrix n ℂ}
    (h : M ∈ AndersonWeippertQubitControl.pauli n) (c : ℂ) (hc : ‖c‖ = 1) :
    c • M ∈ AndersonWeippertQubitControl.pauli n := by
  rcases h with ⟨d, a, b, hd, rfl⟩
  exact ⟨c * d, a, b, by simp [hc, hd], smul_smul c d _⟩

private def awH : AWRing := QuadraticAlgebra.C QuadraticAlgebra.omega
private def awI : AWRing := QuadraticAlgebra.omega
private def awHalf : AWRing := QuadraticAlgebra.C (QuadraticAlgebra.C (1 / 2))
private def awA : AWRing := awHalf * (1 + awI)
private def awB : AWRing := awHalf * (awI - 1)

private def awIndex (i : AWBits 2) : Fin 4 :=
  ⟨(i 0).val + 2 * (i 1).val, by
    have h0 := ZMod.val_lt (i 0)
    have h1 := ZMod.val_lt (i 1)
    omega⟩

private def awMatrix : AWMatrix 2 AWRing :=
  fun i j => (!![awH, awH, 0, 0;
                0, 0, awB, -awB;
                0, 0, awH, awH;
                -awA, awA, 0, 0] : Matrix (Fin 4) (Fin 4) AWRing) (awIndex i) (awIndex j)

private noncomputable def awGate : AWMatrix 2 ℂ := awLift awMatrix

private theorem awMatrix_unit : awMatrix * star awMatrix = 1 := by decide +kernel
private theorem awMatrix_eight : awMatrix ^ 8 = 1 := by
  rw [show (8 : ℕ) = 2 * 2 * 2 by decide, pow_mul, pow_mul]
  decide +kernel

private theorem awGate_unit : awGate ∈ Matrix.unitaryGroup (AWBits 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [awGate, ← awLift_star, ← awLift_mul, awMatrix_unit, awLift_one])

private def awBits (i : Fin 4) : AWBits 2 :=
  ![(i.val % 2 : ℕ), (i.val / 2 : ℕ)]


private theorem awBits_index (i : AWBits 2) : awBits (awIndex i) = i := by revert i; decide +kernel

private def awPhase : Fin 4 → AWRing := ![1, awI, -1, -awI]

private theorem awPhase_unit (i : Fin 4) : ‖awComplexMap (awPhase i)‖ = 1 := by
  have hi : awComplexMap awI = Complex.I := by
    simp [awI, awComplex_apply]
  fin_cases i <;> simp [awPhase, hi]

private def awConj {n : ℕ} (M P : AWMatrix n AWRing) : AWMatrix n AWRing :=
  M * P * star M

private theorem awLift_conj {n : ℕ} (M P : AWMatrix n AWRing) :
    awLift (awConj M P) = awLift M * awLift P * star (awLift M) := by
  simp only [awConj, awLift_mul, awLift_star]

private def awGateConj (a b : AWBits 2) : AWMatrix 2 AWRing :=
  awConj awMatrix (awBitPauli a b)

private def awMono (a : AWBits 2) (f : AWBits 2 → AWRing) : AWMatrix 2 AWRing :=
  fun i j => if i = j + a then f j else 0

private def awSign (b j : AWBits 2) : AWRing :=
  ∏ t : Fin 2, (-1 : AWRing) ^ (b t * j t).val

private theorem awPauli_mono (a b : AWBits 2) :
    awBitPauli a b = awMono a (awSign b) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j + a
  · subst i
    simp [awBitPauli, awMono, awSign]
  · obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t + a t := by
      by_contra! hh
      exact h (funext hh)
    simpa only [awMono, ite_eq_right h, awBitPauli] using
      (Finset.prod_eq_zero (Finset.mem_univ t)
        (ite_eq_right ht : (if i t = j t + a t then (-1 : AWRing) ^ (b t * j t).val else 0) = 0))

private theorem awAdd_self (a : AWBits 2) : a + a = 0 := by
  funext t
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (a t)

private theorem awMono_mul (a b : AWBits 2) (f g : AWBits 2 → AWRing) :
    awMono a f * awMono b g = awMono (b + a) (fun j => f (j + b) * g j) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + b)]
  · simp only [awMono, ite_eq_left, add_assoc]
    split <;> simp_all
  · intro k _ hk
    simp [awMono, hk]
  · simp

private theorem awMono_star (a : AWBits 2) (f : AWBits 2 → AWRing) :
    star (awMono a f) = awMono a (fun j => star (f (j + a))) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.star_apply]
  have h : j = i + a ↔ i = j + a := by
    constructor <;> intro he
    · rw [he, add_assoc, awAdd_self, add_zero]
    · rw [he, add_assoc, awAdd_self, add_zero]
  simp only [awMono, h, apply_ite star, star_zero]
  split
  · rename_i he
    rw [he]
  · rfl

private theorem awMono_zero : awMono 0 (fun _ => 1) = 1 := by
  apply Matrix.ext
  intro i j
  simp [awMono, Matrix.one_apply]

private def awConjDescription : Fin 16 → Fin 4 × (Fin 4 → AWRing) :=
  ![
    (0, ![1, 1, 1, 1]),
    (3, ![-(awH * (1 + awI)), -(awH * (1 + awI)), awH * (awI - 1), awH * (awI - 1)]),
    (0, ![1, -1, -1, 1]),
    (3, ![-(awH * (1 + awI)), awH * (1 + awI), -(awH * (awI - 1)), awH * (awI - 1)]),
    (0, ![1, -1, 1, -1]),
    (3, ![awH * (1 + awI), -(awH * (1 + awI)), -(awH * (awI - 1)), awH * (awI - 1)]),
    (0, ![1, 1, -1, -1]),
    (3, ![awH * (1 + awI), awH * (1 + awI), awH * (awI - 1), awH * (awI - 1)]),
    (2, ![1, awI, 1, -awI]),
    (1, ![awH * (awI - 1), -(awH * (1 + awI)), -(awH * (1 + awI)), awH * (awI - 1)]),
    (2, ![1, -awI, -1, -awI]),
    (1, ![awH * (awI - 1), awH * (1 + awI), awH * (1 + awI), awH * (awI - 1)]),
    (2, ![1, -awI, 1, awI]),
    (1, ![-(awH * (awI - 1)), -(awH * (1 + awI)), awH * (1 + awI), awH * (awI - 1)]),
    (2, ![1, awI, -1, awI]),
    (1, ![-(awH * (awI - 1)), awH * (1 + awI), -(awH * (1 + awI)), awH * (awI - 1)])
  ]

private def awD (p : Fin 16) : AWBits 2 := awBits (awConjDescription p).1
private def awF (p : Fin 16) (j : AWBits 2) : AWRing := (awConjDescription p).2 (awIndex j)
private def awPA (p : Fin 16) : AWBits 2 := awBits ⟨p.val / 4, by omega⟩
private def awPB (p : Fin 16) : AWBits 2 := awBits ⟨p.val % 4, by omega⟩

private theorem awGateConj_mono (p : Fin 16) :
    awGateConj (awPA p) (awPB p) = awMono (awD p) (awF p) := by
  fin_cases p <;> decide +kernel

private theorem awF_unit (p : Fin 16) (j : Fin 4) :
    awF p (awBits j) * star (awF p (awBits j)) = 1 := by
  fin_cases p <;> (revert j; decide +kernel)

private theorem awGateConj_unit (p : Fin 16) :
    awGateConj (awPA p) (awPB p) * star (awGateConj (awPA p) (awPB p)) = 1 := by
  rw [awGateConj_mono, awMono_star, awMono_mul, awAdd_self, ← awMono_zero]
  congr 1
  funext j
  simpa only [awBits_index] using awF_unit p (awIndex (j + awD p))

/- For each Pauli conjugate, the change of its monomial phases under a bit
   flip is a Pauli sign times a phase in {1,i,-1,-i}. -/
private def awDerivative : Fin 16 → Fin 4 → Fin 4 × Fin 4 :=
  ![
    ![(0, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (0, 0), (2, 1), (2, 1)],
    ![(0, 0), (0, 2), (0, 2), (0, 0)],
    ![(0, 0), (0, 2), (2, 3), (2, 1)],
    ![(0, 0), (0, 2), (0, 0), (0, 2)],
    ![(0, 0), (0, 2), (2, 1), (2, 3)],
    ![(0, 0), (0, 0), (0, 2), (0, 2)],
    ![(0, 0), (0, 0), (2, 3), (2, 3)],
    ![(0, 0), (3, 3), (1, 0), (2, 1)],
    ![(0, 0), (3, 3), (3, 3), (0, 0)],
    ![(0, 0), (3, 1), (1, 2), (2, 1)],
    ![(0, 0), (3, 1), (3, 1), (0, 0)],
    ![(0, 0), (3, 1), (1, 0), (2, 3)],
    ![(0, 0), (3, 1), (3, 3), (0, 2)],
    ![(0, 0), (3, 3), (1, 2), (2, 3)],
    ![(0, 0), (3, 3), (3, 1), (0, 2)]
  ]

private theorem awSign_add_left_finite (a b j : Fin 4) :
    awSign (awBits a + awBits b) (awBits j) =
      awSign (awBits a) (awBits j) * awSign (awBits b) (awBits j) := by
  revert a b j
  decide +kernel

private theorem awSign_add_right_finite (a j k : Fin 4) :
    awSign (awBits a) (awBits j + awBits k) =
      awSign (awBits a) (awBits j) * awSign (awBits a) (awBits k) := by
  revert a j k
  decide +kernel

private theorem awSign_add_left (a b j : AWBits 2) :
    awSign (a + b) j = awSign a j * awSign b j := by
  simpa only [awBits_index] using awSign_add_left_finite (awIndex a) (awIndex b) (awIndex j)

private theorem awSign_add_right (a j k : AWBits 2) :
    awSign a (j + k) = awSign a j * awSign a k := by
  simpa only [awBits_index] using awSign_add_right_finite (awIndex a) (awIndex j) (awIndex k)

private theorem awSign_unit (a j : AWBits 2) : ‖awComplexMap (awSign a j)‖ = 1 := by
  simp [awSign]

private theorem awCert_entry (p : Fin 16) (x j : Fin 4) :
    let d := awD p
    let v := awBits j
    let output := awDerivative p x
    awF p (v + d + awBits x) * star (awF p (v + d)) =
      awPhase output.2 * awSign (awBits output.1) v := by
  fin_cases p <;> fin_cases x <;> (revert j; decide +kernel)

private theorem awConj_certificate (p q : Fin 16) :
    let output := awDerivative p (awIndex (awPA q))
    awConj (awGateConj (awPA p) (awPB p)) (awBitPauli (awPA q) (awPB q)) =
      (awPhase output.2 * awSign (awPB q) (awD p)) • awBitPauli (awPA q)
        (awBits output.1 + awPB q) := by
  dsimp only
  rw [awConj, awGateConj_mono, awPauli_mono, awPauli_mono, awMono_star, awMono_mul, awMono_mul]
  have heq : awD p + (awPA q + awD p) = awPA q := by
    calc
      awD p + (awPA q + awD p) = (awD p + awD p) + awPA q := by abel
      _ = awPA q := by rw [awAdd_self, zero_add]
  rw [heq]
  apply Matrix.ext
  intro i j
  simp only [awMono, Matrix.smul_apply, smul_eq_mul]
  split
  · have hh := awCert_entry p (awIndex (awPA q)) (awIndex j)
    dsimp only at hh
    rw [awBits_index, awBits_index] at hh
    rw [awSign_add_left, awSign_add_right (awPB q) j (awD p)]
    calc
      _ = (awF p (j + awD p + awPA q) * star (awF p (j + awD p))) *
          (awSign (awPB q) j * awSign (awPB q) (awD p)) := by ring
      _ = _ := by rw [hh]; ring
  · simp
private def awPairIndex (a b : AWBits 2) : Fin 16 :=
  ⟨4 * (awIndex a).val + (awIndex b).val, by
    have ha := (awIndex a).isLt
    have hb := (awIndex b).isLt
    omega⟩

private theorem awPairIndex_div (a b : AWBits 2) :
    awBits ⟨(awPairIndex a b).val / 4, by have h := (awPairIndex a b).isLt; omega⟩ = a := by
  convert awBits_index a using 2
  ext
  have hb := (awIndex b).isLt
  change (4 * (awIndex a).val + (awIndex b).val) / 4 = (awIndex a).val
  omega

private theorem awPairIndex_mod (a b : AWBits 2) :
    awBits ⟨(awPairIndex a b).val % 4, by omega⟩ = b := by
  convert awBits_index b using 2
  ext
  have hb := (awIndex b).isLt
  change (4 * (awIndex a).val + (awIndex b).val) % 4 = (awIndex b).val
  omega

private theorem awLift_smul {n : ℕ} (c : AWRing) (M : AWMatrix n AWRing) :
    awLift (c • M) = awComplexMap c • awLift M := by
  apply Matrix.ext
  intro i j
  simp only [awLift_entry, Matrix.smul_apply, smul_eq_mul, map_mul]

private theorem awScale_inside {n : ℕ} (M P : AWMatrix n ℂ) (c : ℂ) :
    M * (c • P) * star M = c • (M * P * star M) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem awConj_clifford (a b : AWBits 2) :
    awLift (awGateConj a b) ∈ AndersonWeippertQubitControl.cliffordHierarchy 2 2 := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [← awLift_star, ← awLift_mul]
    have h := awGateConj_unit (awPairIndex a b)
    rw [awPA, awPB, awPairIndex_div, awPairIndex_mod] at h
    rw [h, awLift_one]
  · intro P hP
    rcases hP with ⟨c, x, y, hc, rfl⟩
    change awLift (awGateConj a b) * (c • (awBitPauli x y : AWMatrix 2 ℂ)) * star (awLift (awGateConj a b)) ∈
      AndersonWeippertQubitControl.pauli 2
    rw [awScale_inside]
    apply awPauli_phase _ _ hc
    rw [← awLift_pauli x y, ← awLift_conj]
    have h := awConj_certificate (awPairIndex a b) (awPairIndex x y)
    dsimp only at h
    simp only [awPA, awPB, awPairIndex_div, awPairIndex_mod] at h
    rw [h, awLift_smul, awLift_pauli, map_mul]
    exact awPauli_phase (awPauli_mem _ _) _ (by simp [awPhase_unit, awSign_unit])

private theorem awClifford_phase {n : ℕ} {M : AWMatrix n ℂ}
    (h : M ∈ AndersonWeippertQubitControl.cliffordHierarchy n 2) (c : ℂ) (hc : ‖c‖ = 1) :
    c • M ∈ AndersonWeippertQubitControl.cliffordHierarchy n 2 := by
  have hc' : c * star c = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  rcases h with ⟨hunit, hpauli⟩
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star c) c,
      hc', one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp hunit
  · intro P hP
    simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (star c) c, hc', one_smul]
    exact hpauli P hP

private theorem awGate_level :
    awGate ∈ AndersonWeippertQubitControl.cliffordHierarchy 2 3 := by
  refine ⟨awGate_unit, ?_⟩
  intro P hP
  rcases hP with ⟨c, a, b, hc, rfl⟩
  change awGate * (c • (awBitPauli a b : AWMatrix 2 ℂ)) * star awGate ∈
    AndersonWeippertQubitControl.cliffordHierarchy 2 2
  rw [awScale_inside]
  apply awClifford_phase _ _ hc
  simpa only [awGate, awGateConj, awLift_conj, awLift_pauli] using awConj_clifford a b
private theorem awMatrix_four_zero : (awMatrix ^ 4) (awBits 0) (awBits 0) = 0 := by
  rw [show awMatrix ^ 4 = (awMatrix ^ 2) ^ 2 by rw [← pow_mul]]
  decide +kernel

private theorem awGate_four_ne_one : awGate ^ 4 ≠ 1 := by
  intro h
  have h' := congrArg (fun M : AWMatrix 2 ℂ => M (awBits 0) (awBits 0)) h
  rw [awGate, ← awLift_pow, awLift_entry, awMatrix_four_zero, map_zero,
    Matrix.one_apply_eq] at h'
  exact zero_ne_one h'

private theorem awGate_exact_order : orderOf awGate = 8 := by
  have h8 : awGate ^ 8 = 1 := by
    rw [awGate, ← awLift_pow, awMatrix_eight, awLift_one]
  have hd : orderOf awGate ∣ 2 ^ 3 := orderOf_dvd_iff_pow_eq_one.mpr h8
  obtain ⟨m, hmBound, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hlt : ¬ m ≤ 2 := fun hh => awGate_four_ne_one
    (orderOf_dvd_iff_pow_eq_one.mp (by rw [hm]; exact pow_dvd_pow 2 hh))
  have hm3 : m = 3 := by omega
  simpa [hm3] using hm
private def awSplit : AWBits 2 ⊕ AWBits 2 ≃ AWBits 3 where
  toFun := fun s => s.elim (fun i => Fin.cons (0 : ZMod 2) i) (fun i => Fin.cons (1 : ZMod 2) i)
  invFun := fun i => if i 0 = 0 then Sum.inl (Fin.tail i) else Sum.inr (Fin.tail i)
  left_inv := by
    rintro (i | i) <;> simp
  right_inv := by
    intro i
    have hi : i 0 = 0 ∨ i 0 = 1 := by
      exact (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (i 0)
    rcases hi with hi | hi
    · simpa [hi] using Fin.cons_self_tail i
    · simpa [hi] using Fin.cons_self_tail i

private def awBlocks (A B C D : AWMatrix 2 ℂ) : AWMatrix 3 ℂ :=
  Matrix.reindexRingEquiv ℂ awSplit (Matrix.fromBlocks A B C D)

private theorem awBlocks_apply (A B C D : AWMatrix 2 ℂ) (i j : AWBits 2 ⊕ AWBits 2) :
    awBlocks A B C D (awSplit i) (awSplit j) = Matrix.fromBlocks A B C D i j := by
  change Matrix.fromBlocks A B C D (awSplit.symm (awSplit i)) (awSplit.symm (awSplit j)) = _
  simp

private theorem awBlocks_mul (A B C D E F G H : AWMatrix 2 ℂ) :
    awBlocks A B C D * awBlocks E F G H =
      awBlocks (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  rw [awBlocks, awBlocks, awBlocks, ← map_mul, Matrix.fromBlocks_multiply]

private theorem awBlocks_star (A B C D : AWMatrix 2 ℂ) :
    star (awBlocks A B C D) = awBlocks (star A) (star C) (star B) (star D) := by
  ext i j
  obtain ⟨i, rfl⟩ := awSplit.surjective i
  obtain ⟨j, rfl⟩ := awSplit.surjective j
  rw [Matrix.star_apply, awBlocks_apply, awBlocks_apply]
  cases i <;> cases j <;> rfl

private theorem awControlled_blocks (M : AWMatrix 2 ℂ) :
    AndersonWeippertQubitControl.controlled M = awBlocks 1 0 0 M := by
  ext i j
  obtain ⟨i, rfl⟩ := awSplit.surjective i
  obtain ⟨j, rfl⟩ := awSplit.surjective j
  rw [awBlocks_apply]
  cases i <;> cases j <;>
    simp [awSplit, AndersonWeippertQubitControl.controlled, Matrix.fromBlocks, Matrix.one_apply]

private theorem awFlip_blocks (a : AWBits 2) :
    awBitPauli (R := ℂ) (Fin.cons 1 a) 0 =
      awBlocks 0 (awBitPauli a 0) (awBitPauli a 0) 0 := by
  ext i j
  obtain ⟨i, rfl⟩ := awSplit.surjective i
  obtain ⟨j, rfl⟩ := awSplit.surjective j
  rw [awBlocks_apply]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  cases i <;> cases j <;>
    simp [awSplit, Matrix.fromBlocks, awBitPauli, Fin.prod_univ_succ, h]

private theorem awPauli_zero : awBitPauli (R := ℂ) (0 : AWBits 2) 0 = 1 := by
  have h : awBitPauli (R := AWRing) (0 : AWBits 2) 0 = 1 := by decide +kernel
  rw [← awLift_pauli, h, awLift_one]

private def awShift : AWBits 2 := awBits 2

private def awX : AWMatrix 2 AWRing := awBitPauli awShift 0

private theorem awX_self : star (awLift awX) = awLift awX := by
  rw [← awLift_star, show star awX = awX by decide +kernel]

private def awW : AWMatrix 2 AWRing := awMatrix * awX

private noncomputable def awOff (W : AWMatrix 2 ℂ) : AWMatrix 3 ℂ :=
  awBlocks 0 (star W) W 0

private noncomputable def awControlPauli : AWMatrix 3 ℂ :=
  awBitPauli (Fin.cons 1 (0 : AWBits 2)) 0

private theorem awControlPauli_mem :
    awControlPauli ∈ AndersonWeippertQubitControl.pauli 3 :=
  awPauli_mem _ _

private noncomputable def awBothPauli : AWMatrix 3 ℂ :=
  awBitPauli (Fin.cons 1 awShift) 0

private theorem awBothPauli_mem :
    awBothPauli ∈ AndersonWeippertQubitControl.pauli 3 :=
  awPauli_mem _ _

private theorem awControlled_conj :
    AndersonWeippertQubitControl.controlled awGate * awBothPauli *
      star (AndersonWeippertQubitControl.controlled awGate) = awOff (awLift awW) := by
  rw [awControlled_blocks, awBothPauli, awFlip_blocks, ← awLift_pauli awShift 0,
    awBlocks_star, awBlocks_mul, awBlocks_mul]
  rw [show (awBitPauli awShift 0 : AWMatrix 2 AWRing) = awX from rfl]
  simp [awOff, awW, awGate, awLift_mul, awX_self]

private theorem awOff_conj (W : AWMatrix 2 ℂ) :
    awOff W * awControlPauli * star (awOff W) = awOff (W * W) := by
  rw [awControlPauli, awFlip_blocks, awPauli_zero, awOff, awBlocks_star,
    awBlocks_mul, awBlocks_mul]
  simp [awOff]

/- The conjugations by the control flip alternate between the two exact powers. -/
private def awWtwo : AWMatrix 2 AWRing :=
  fun i j =>
    (!![ awHalf, awHalf, -awHalf * awH * (1 + awI), awHalf * awH * (1 + awI);
         awHalf * awI, -awHalf * awI, awHalf * awH * (awI - 1), awHalf * awH * (awI - 1);
         awHalf * awH * (awI - 1), -awHalf * awH * (awI - 1), awHalf, awHalf;
         -awHalf * awH * (1 + awI), -awHalf * awH * (1 + awI), -awHalf * awI, awHalf * awI
       ] : Matrix (Fin 4) (Fin 4) AWRing) (awIndex i) (awIndex j)

private def awWfour : AWMatrix 2 AWRing :=
  fun i j =>
    (!![ awHalf, -awHalf * awI, -awHalf * awH * (1 + awI), awHalf * awH * (awI - 1);
         awHalf, awHalf * awI, awHalf * awH * (1 + awI), awHalf * awH * (awI - 1);
         awHalf * awH * (awI - 1), -awHalf * awH * (1 + awI), awHalf, awHalf * awI;
         -awHalf * awH * (awI - 1), -awHalf * awH * (1 + awI), awHalf, -awHalf * awI
       ] : Matrix (Fin 4) (Fin 4) AWRing) (awIndex i) (awIndex j)

private theorem awW_square : awW * awW = awWtwo := by decide +kernel
private theorem awWtwo_square : awWtwo * awWtwo = awWfour := by decide +kernel
private theorem awWfour_square : awWfour * awWfour = awWtwo := by decide +kernel

private theorem awPauli_row {n : ℕ} {M : AWMatrix n ℂ}
    (hM : M ∈ AndersonWeippertQubitControl.pauli n)
    {i j k : AWBits n} (hj : M i j ≠ 0) (hk : M i k ≠ 0) : j = k := by
  rcases hM with ⟨c, a, b, _, rfl⟩
  have nonzero_implies_match (v : AWBits n)
      (hv : (c • awBitPauli a b : AWMatrix n ℂ) i v ≠ 0)
      (t : Fin n) : i t = v t + a t := by
    by_contra ht
    apply hv
    change c * (∏ s : Fin n, if i s = v s + a s then (-1 : ℂ) ^ (b s * v s).val else 0) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht), mul_zero]
  funext t
  exact add_right_cancel ((nonzero_implies_match j hj t).symm.trans (nonzero_implies_match k hk t))

private theorem awBlocks_notPauli_left (A B C D : AWMatrix 2 ℂ) (i j k : AWBits 2)
    (hjk : j ≠ k) (hj : C i j ≠ 0) (hk : C i k ≠ 0) :
    awBlocks A B C D ∉ AndersonWeippertQubitControl.pauli 3 := by
  intro h
  apply hjk
  have h' := awPauli_row h (i := awSplit (.inr i)) (j := awSplit (.inl j))
    (k := awSplit (.inl k))
  have heq := awSplit.injective (h' (by simpa only [awBlocks_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hj)
    (by simpa only [awBlocks_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hk))
  exact Sum.inl.inj heq

private theorem awBlocks_notPauli_right (A B C D : AWMatrix 2 ℂ) (i j k : AWBits 2)
    (hjk : j ≠ k) (hj : D i j ≠ 0) (hk : D i k ≠ 0) :
    awBlocks A B C D ∉ AndersonWeippertQubitControl.pauli 3 := by
  intro h
  apply hjk
  have h' := awPauli_row h (i := awSplit (.inr i)) (j := awSplit (.inr j))
    (k := awSplit (.inr k))
  have heq := awSplit.injective (h' (by simpa only [awBlocks_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hj)
    (by simpa only [awBlocks_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hk))
  exact Sum.inr.inj heq

private theorem awH_nonzero : awComplexMap awH ≠ 0 := by
  have hz : awComplexMap awH = (awRealRoot : ℂ) := by
    simp [awComplex_apply, awH, awRealMap, QuadraticAlgebra.lift_apply_apply]
  rw [hz, Complex.ofReal_ne_zero]
  intro he
  simpa [he] using awRealRoot_sq

private theorem awHalf_image : awComplexMap awHalf = (1 / 2 : ℂ) := by
  simp [awHalf]

private theorem awHalf_nonzero : awComplexMap awHalf ≠ 0 := by
  rw [awHalf_image]
  norm_num

private theorem awHalf_I_nonzero : awComplexMap (-awHalf * awI) ≠ 0 := by
  have hi : awComplexMap awI = Complex.I := by simp [awI, awComplex_apply]
  rw [map_mul, map_neg, hi, awHalf_image]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

private theorem awLift_entry_ne {M : AWMatrix 2 AWRing} {i j : AWBits 2}
    {c : AWRing} (h : M i j = c) (hc : awComplexMap c ≠ 0) : awLift M i j ≠ 0 := by
  simpa only [awLift_entry, h] using hc

private theorem awControlled_notPauli :
    AndersonWeippertQubitControl.controlled awGate ∉ AndersonWeippertQubitControl.pauli 3 := by
  rw [awControlled_blocks]
  exact awBlocks_notPauli_right _ _ _ _ (awBits 0) (awBits 0) (awBits 1)
    (by decide +kernel) (awLift_entry_ne (by decide +kernel) awH_nonzero)
    (awLift_entry_ne (by decide +kernel) awH_nonzero)

private theorem awOffW_notPauli :
    awOff (awLift awW) ∉ AndersonWeippertQubitControl.pauli 3 :=
  awBlocks_notPauli_left _ _ _ _ (awBits 0) (awBits 2) (awBits 3)
    (by decide +kernel) (awLift_entry_ne (by decide +kernel) awH_nonzero)
    (awLift_entry_ne (by decide +kernel) awH_nonzero)

private theorem awOffWtwo_notPauli :
    awOff (awLift awWtwo) ∉ AndersonWeippertQubitControl.pauli 3 :=
  awBlocks_notPauli_left _ _ _ _ (awBits 0) (awBits 0) (awBits 1)
    (by decide +kernel) (awLift_entry_ne (by decide +kernel) awHalf_nonzero)
    (awLift_entry_ne (by decide +kernel) awHalf_nonzero)

private theorem awOffWfour_notPauli :
    awOff (awLift awWfour) ∉ AndersonWeippertQubitControl.pauli 3 :=
  awBlocks_notPauli_left _ _ _ _ (awBits 0) (awBits 0) (awBits 1)
    (by decide +kernel) (awLift_entry_ne (by decide +kernel) awHalf_nonzero)
    (awLift_entry_ne (by decide +kernel) awHalf_I_nonzero)

private theorem awCycle_outside (k : ℕ) :
    awOff (awLift awWtwo) ∉ AndersonWeippertQubitControl.cliffordHierarchy 3 k ∧
    awOff (awLift awWfour) ∉ AndersonWeippertQubitControl.cliffordHierarchy 3 k := by
  induction k with
  | zero => exact ⟨id, id⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨awOffWtwo_notPauli, awOffWfour_notPauli⟩
    | succ k =>
      constructor <;> intro h
      · have h' := h.2 _ awControlPauli_mem
        rw [awOff_conj, ← awLift_mul, awWtwo_square] at h'
        exact ih.2 h'
      · have h' := h.2 _ awControlPauli_mem
        rw [awOff_conj, ← awLift_mul, awWfour_square] at h'
        exact ih.1 h'

private theorem awOffW_outside (k : ℕ) :
    awOff (awLift awW) ∉ AndersonWeippertQubitControl.cliffordHierarchy 3 k := by
  cases k with
  | zero => exact id
  | succ k =>
    cases k with
    | zero => exact awOffW_notPauli
    | succ k =>
      intro h
      have h' := h.2 _ awControlPauli_mem
      rw [awOff_conj, ← awLift_mul, awW_square] at h'
      exact (awCycle_outside (k + 1)).1 h'

private theorem awControlled_outside (k : ℕ) :
    AndersonWeippertQubitControl.controlled awGate ∉
      AndersonWeippertQubitControl.cliffordHierarchy 3 k := by
  cases k with
  | zero => exact id
  | succ k =>
    cases k with
    | zero => exact awControlled_notPauli
    | succ k =>
      intro h
      have h' := h.2 _ awBothPauli_mem
      rw [awControlled_conj] at h'
      exact awOffW_outside (k + 1) h'

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨k, hk⟩ := h 2 awGate awGate_unit ⟨3, awGate_level⟩ ⟨3, awGate_exact_order⟩
  exact awControlled_outside k hk
