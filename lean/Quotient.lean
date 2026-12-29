import Kirchhoff
import Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix Finset SimpleGraph
open scoped Classical
namespace P285
noncomputable section

variable {V I R : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [CommRing R]

/-- A division-free block form of the rectangular determinant identity. -/
theorem det_layer_blocks (D : Matrix V V R) (d : Matrix I I R) (U : Matrix V I R)
    (B : Matrix I V R) (h : D * U = U * d) :
    (D - U * B).det * d.det = D.det * (d - B * U).det := by
  have he : fromBlocks (D - U * B) U 0 (1 : Matrix I I R) *
      fromBlocks (1 : Matrix V V R) 0 B d =
      fromBlocks D 0 B (d - B * U) *
      fromBlocks (1 : Matrix V V R) U 0 (1 : Matrix I I R) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add,
      add_zero, sub_add_cancel, add_sub_cancel, h]
  have hdet := congrArg Matrix.det he
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul,
    mul_one] using hdet

def layerBlock (f : V → I) (D : I → R) (A : Matrix I I R) : Matrix V V R :=
  of fun x y => (if x = y then D (f x) else 0) - A (f x) (f y)

def layerQuotient (m : I → ℕ) (D : I → R) (A : Matrix I I R) : Matrix I I R :=
  of fun i j => (if i = j then D i else 0) - (m j : R) * A i j

theorem layerBlock_det [IsDomain R] (f : V → I) (m : I → ℕ) (D : I → R) (A : Matrix I I R)
    (hm : ∀ i, (univ.filter fun x => f x = i).card = m i) (hp : ∀ i, 0 < m i)
    (hd : ∀ i, D i ≠ 0) :
    (layerBlock f D A).det =
      (∏ i, D i ^ (m i - 1)) * (layerQuotient m D A).det := by
  let U : Matrix V I R := of fun x j => if f x = j then 1 else 0
  let B : Matrix I V R := of fun i x => A i (f x)
  have hu : diagonal (D ∘ f) * U = U * diagonal D := by
    ext x i
    rw [diagonal_mul, mul_diagonal]
    by_cases h : f x = i <;> simp [U, h]
  have hL : diagonal (D ∘ f) - U * B = layerBlock f D A := by
    ext x y
    simp [U, B, layerBlock, Matrix.mul_apply, diagonal_apply, ite_mul]
  have hQ : diagonal D - B * U = layerQuotient m D A := by
    ext i j
    simp only [Matrix.sub_apply, diagonal_apply, layerQuotient, of_apply, Matrix.mul_apply, B, U,
      mul_ite, mul_one, mul_zero, ← sum_filter]
    congr 1
    rw [sum_congr (s₂ := univ.filter fun x => f x = j) (g := fun _ => A i j) rfl
      (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, hm, nsmul_eq_mul]
  have hprod : (∏ x, D (f x)) = (∏ i, D i ^ (m i - 1)) * ∏ i, D i := by
    rw [← Finset.prod_fiberwise univ f (fun x => D (f x)), ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [prod_congr (s₂ := univ.filter fun x => f x = i) (g := fun _ => D i) rfl
      (fun x hx => by rw [(mem_filter.mp hx).2]), prod_const, hm,
      ← pow_succ, Nat.sub_add_cancel (hp i)]
  have he := det_layer_blocks _ _ U B hu
  rw [hL, hQ, det_diagonal, det_diagonal, show D ∘ f = fun x => D (f x) from rfl, hprod,
    mul_right_comm _ (∏ i, D i)] at he
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => hd i) he

variable {d : ℕ}

/-- The root just before index zero has already been removed. -/
def pathMinor (a b : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  of fun i j => (if i = j then a i + b i else 0) -
    ((if j.val + 1 = i.val then a i else 0) + (if i.val + 1 = j.val then b i else 0))

/-- The lower triangular matrix of partial sums turns the path minor into
an upper triangular matrix with the incoming weights on its diagonal. -/
theorem pathMinor_det (a b : Fin d → R) (hb : ∀ i : Fin d, i.val + 1 = d → b i = 0) :
    (pathMinor a b).det = ∏ i, a i := by
  let L : Matrix (Fin d) (Fin d) R := of fun k j => if j ≤ k then 1 else 0
  have hl : L.IsLowerTriangular := by
    intro i j h
    exact if_neg (not_le.mpr (show i < j from h))
  have hdet : L.det = 1 := by
    rw [det_of_isLowerTriangular L hl]
    simp [L]
  have hclosed (i j : Fin d) (h : j ≤ i) :
      (pathMinor a b * L) i j = if j = i then a i else 0 := by
    have hprev : (∑ k : Fin d, (if k.val + 1 = i.val then a i else 0) * L k j) =
        if j = i then 0 else a i := by
      by_cases he : j = i
      · subst j
        rw [if_pos rfl]
        apply sum_eq_zero
        intro k _
        by_cases hk : k.val + 1 = i.val
        · simp [L, show ¬ i ≤ k by omega]
        · simp [hk]
      · let p : Fin d := ⟨i.val - 1, by omega⟩
        have hp : p.val + 1 = i.val := by dsimp [p]; omega
        have hpj : j ≤ p := by dsimp [p]; omega
        rw [sum_eq_single p]
        · simp [hp, L, hpj, he]
        · intro k _ hk
          simp [show k.val + 1 ≠ i.val by omega]
        · simp
    have hnext : (∑ k : Fin d, (if i.val + 1 = k.val then b i else 0) * L k j) =
        b i := by
      by_cases hi : i.val + 1 = d
      · simp [hb i hi]
      · let p : Fin d := ⟨i.val + 1, by omega⟩
        have hp : i.val + 1 = p.val := rfl
        have hpj : j ≤ p := by dsimp [p]; omega
        rw [sum_eq_single p]
        · simp [hp, L, hpj]
        · intro k _ hk
          simp [show i.val + 1 ≠ k.val by omega]
        · simp
    rw [Matrix.mul_apply]
    simp only [pathMinor, of_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    rw [hprev, hnext]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    have hLij : L i j = 1 := if_pos h
    rw [hLij]
    by_cases he : j = i <;> simp [he]
  have hu : (pathMinor a b * L).IsUpperTriangular := by
    intro i j hij
    have h : j < i := hij
    rw [hclosed i j h.le, if_neg h.ne]
  rw [← mul_one (pathMinor a b).det, ← hdet, ← det_mul, det_of_isUpperTriangular hu]
  exact prod_congr rfl fun i _ => (hclosed i i le_rfl).trans (if_pos rfl)

def layerWeight (t : ℕ → R) (i j : ℕ) : R :=
  (if j + 1 = i then t j else 0) + (if i + 1 = j then t i else 0)

def layerDegree (m : ℕ → ℕ) (t : ℕ → R) (j : ℕ) : R :=
  (m (j-1) : R) * t (j-1) + (m (j+1) : R) * t j

theorem quotient_path_det (m : ℕ → ℕ) (t : ℕ → R) (hl : m (d+2) = 0) :
    (layerQuotient (fun i : Fin d => m (i.val+2))
      (fun i => layerDegree m t (i.val+2))
      (of fun i j => layerWeight t (i.val+2) (j.val+2))).det =
      ∏ i : Fin d, (m (i.val+1) : R) * t (i.val+1) := by
  let a : Fin d → R := fun i => (m (i.val+1) : R) * t (i.val+1)
  let b : Fin d → R := fun i => (m (i.val+3) : R) * t (i.val+2)
  refine Eq.trans (congrArg Matrix.det ?_) (pathMinor_det a b ?_)
  · ext i j
    simp only [layerQuotient, pathMinor, layerWeight, layerDegree, of_apply,
      mul_add, mul_ite, mul_zero, a, b]
    congr 1
    congr 1
    · by_cases h : j.val + 1 = i.val
      · rw [if_pos (by omega), if_pos h, show j.val + 2 = i.val + 1 by omega]
      · rw [if_neg (by omega), if_neg h]
    · by_cases h : i.val + 1 = j.val
      · rw [if_pos (by omega), if_pos h, show j.val + 2 = i.val + 3 by omega]
      · rw [if_neg (by omega), if_neg h]
  · intro i hi
    simp [b, show i.val + 3 = d + 2 by omega, hl]

variable {G : SimpleGraph V} {f : V → ℕ} {m : ℕ → ℕ} {w : Sym2 V → R} {t : ℕ → R}

omit [Fintype V] [DecidableEq V] in
theorem layerWeight_entry
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hw : ∀ x y, f x + 1 = f y → w s(x,y) = t (f x)) (x y : V) :
    (if G.Adj x y then w s(x,y) else 0) = layerWeight t (f x) (f y) := by
  by_cases h : f x + 1 = f y
  · simp [layerWeight, ha, h, hw x y h, show f y + 1 ≠ f x by omega]
  by_cases h' : f y + 1 = f x
  · have ht : w s(x,y) = t (f y) := by rw [Sym2.eq_swap, hw y x h']
    simp [layerWeight, ha, h, h', ht]
  simp [layerWeight, ha, h, h']

omit [DecidableEq V] in
theorem layer_card (hm : ∀ j, {x | f x = j}.ncard = m j) (j : ℕ) :
    (univ.filter fun x => f x = j).card = m j := by
  rw [← hm, show {x | f x = j} = (↑(univ.filter fun x => f x = j) : Set V) by ext; simp,
    Set.ncard_coe_finset]

omit [DecidableEq V] in
theorem layerDegree_sum (hm : ∀ j, {x | f x = j}.ncard = m j)
    (t : ℕ → R) {i : ℕ} (hi : 1 ≤ i) :
    (∑ x, layerWeight t i (f x)) = layerDegree m t i := by
  unfold layerWeight
  rw [sum_add_distrib]
  have h1 (x : V) : (if f x + 1 = i then t (f x) else 0) =
      if f x = i-1 then t (i-1) else 0 := by
    by_cases h : f x + 1 = i
    · rw [if_pos h, if_pos (by omega), show f x = i-1 by omega]
    · rw [if_neg h, if_neg (by omega)]
  have h2 (x : V) : (if i + 1 = f x then t i else 0) =
      if f x = i+1 then t i else 0 := by simp only [eq_comm]
  simp_rw [h1, h2]
  simp only [← sum_filter, sum_const, layer_card hm, nsmul_eq_mul, layerDegree]

/-- Weighted product on one-based layers. The first layer consists only of r.
Every other layer may have arbitrary positive size, including the last one. -/
theorem weighted_layer_product [IsDomain R] (r : V)
    (hr : ∀ x, f x = 1 ↔ x = r)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d + 1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ∀ j, {x | f x = j}.ncard = m j)
    (hp : ∀ j, 2 ≤ j → j ≤ d + 1 → 0 < m j)
    (hw : ∀ x y, f x + 1 = f y → w s(x,y) = t (f x))
    (hd : ∀ j, 2 ≤ j → j ≤ d + 1 → layerDegree m t j ≠ 0) :
    weightedTrees G w =
      (∏ i : Fin d, layerDegree m t (i.val+2) ^ (m (i.val+2) - 1)) *
      ∏ i : Fin d, (m (i.val+1) : R) * t (i.val+1) := by
  have hl : m (d+2) = 0 := by
    rw [← hm, show {x | f x = d + 2} = (∅ : Set V) from
      Set.eq_empty_of_forall_notMem fun x => by
        change ¬ f x = d + 2
        have := hf x
        omega, Set.ncard_empty]
  have hbounds (x : Away r) : 2 ≤ f x.val ∧ f x.val ≤ d+1 := by
    have := hf x.val
    have hn := mt (hr x.val).mp x.property
    omega
  let F : Away r → Fin d := fun x => ⟨f x.val - 2, by have := hbounds x; omega⟩
  have hF (x : Away r) : (F x).val + 2 = f x.val :=
    Nat.sub_add_cancel (hbounds x).1
  have hcard (i : Fin d) : (univ.filter fun x => F x = i).card = m (i.val + 2) := by
    rw [← layer_card hm]
    refine card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [← hF x, (mem_filter.mp hx).2]⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      have he := (mem_filter.mp hx).2
      have hne : x ≠ r := mt (hr x).mpr (by omega)
      let y : Away r := ⟨x,hne⟩
      have hy := hF y
      change (F y).val + 2 = f x at hy
      exact ⟨y, mem_filter.mpr ⟨mem_univ _, Fin.ext (by omega)⟩, rfl⟩
  let D : Fin d → R := fun i => layerDegree m t (i.val+2)
  let A : Matrix (Fin d) (Fin d) R := of fun i j => layerWeight t (i.val+2) (j.val+2)
  have he : (weightedLap G w).submatrix (fun x : Away r => x.val)
      (fun x : Away r => x.val) = layerBlock F D A := by
    ext x y
    simp only [weightedLap, submatrix_apply, of_apply, layerBlock, D, A, hF]
    by_cases hxy : x = y
    · subst y
      rw [if_pos rfl, if_pos rfl]
      have hh : layerWeight t (f x.val) (f x.val) = 0 := by simp [layerWeight]
      rw [hh, sub_zero, ← layerDegree_sum hm t (hf x.val).1]
      exact sum_congr rfl fun z _ => layerWeight_entry ha hw _ _
    · have hne : x.val ≠ y.val := mt Subtype.ext hxy
      rw [if_neg hxy, if_neg hne, zero_sub, ← layerWeight_entry ha hw]
      split <;> simp
  rw [← weighted_matrix_tree G r, he, layerBlock_det F
    (fun i => m (i.val+2)) D A hcard (fun i => hp _ (by omega) (by omega))
    (fun i => hd _ (by omega) (by omega))]
  exact congrArg (_ * ·) (quotient_path_det m t hl)


theorem weighted_layer_product_Icc [IsDomain R] (r : V)
    (hr : ∀ x, f x = 1 ↔ x = r)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d + 1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ∀ j, {x | f x = j}.ncard = m j)
    (hp : ∀ j, 2 ≤ j → j ≤ d + 1 → 0 < m j)
    (hw : ∀ x y, f x + 1 = f y → w s(x,y) = t (f x))
    (hd : ∀ j, 2 ≤ j → j ≤ d + 1 → layerDegree m t j ≠ 0) :
    weightedTrees G w =
      (∏ j ∈ Icc 2 (d+1), layerDegree m t j ^ (m j - 1)) *
      ∏ j ∈ Icc 1 d, (m j : R) * t j := by
  rw [weighted_layer_product r hr hf ha hm hp hw hd]
  congr 1
  · refine prod_bij (fun i _ => i.val+2) (fun i _ => mem_Icc.mpr (by omega))
      (fun i _ j _ he => Fin.ext (by omega)) ?_ (fun _ _ => rfl)
    intro j hj
    have := mem_Icc.mp hj
    exact ⟨⟨j-2, by omega⟩, mem_univ _, Nat.sub_add_cancel this.1⟩
  · refine prod_bij (fun i _ => i.val+1) (fun i _ => mem_Icc.mpr (by omega))
      (fun i _ j _ he => Fin.ext (by omega)) ?_ (fun _ _ => rfl)
    intro j hj
    have := mem_Icc.mp hj
    exact ⟨⟨j-1, by omega⟩, mem_univ _, Nat.sub_add_cancel this.1⟩

end

/-- The graph-side unit-weight specialization of (2), in the arithmetic
language of Profile.lean. -/
theorem tau_eq_fullProd {V : Type} [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    {d w : ℕ} (hd : 1 ≤ d)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ValidProfile d w (layerSize f)) :
    tau G = fullProd d (layerSize f) := by
  classical
  let := Fintype.ofFinite V
  let m := layerSize f
  have ho : m 1 = 1 := hm.1
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp (show {x | f x = 1}.ncard = 1 from ho)
  have hr' (x : V) : f x = 1 ↔ x = r := by
    change x ∈ {x | f x = 1} ↔ _
    rw [hr, Set.mem_singleton_iff]
  have hp : ∀ j, 1 ≤ j → j ≤ d+1 → 1 ≤ m j := hm.2.1
  have hdeg (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ d+1) :
      layerDegree m (fun _ => (1 : ℤ)) j ≠ 0 := by
    have := hp (j-1) (by omega) (by omega)
    simp only [layerDegree, mul_one]
    omega
  have hl : m (d+2) = 0 := by
    change {x | f x = d+2}.ncard = 0
    rw [show {x | f x = d + 2} = (∅ : Set V) from
      Set.eq_empty_of_forall_notMem fun x => by
        change ¬ f x = d + 2
        have := hf x
        omega, Set.ncard_empty]
  have h := weighted_layer_product_Icc (G := G) (m := m) (w := fun _ => (1 : ℤ))
    r hr' hf ha (fun _ => rfl) (fun j hj hu => hp j (by omega) hu)
    (fun _ _ _ => rfl) hdeg
  rw [weightedTrees_one] at h
  have he : (∏ j ∈ Icc 1 d, (m j : ℤ)) = ∏ j ∈ Icc 2 d, (m j : ℤ) := by
    symm
    refine prod_subset (fun x hx => mem_Icc.mpr (by have := mem_Icc.mp hx; omega)) ?_
    intro x hx hn
    simp only [mem_Icc] at hx hn
    rw [show x = 1 by omega, ho, Nat.cast_one]
  apply Nat.cast_injective (R := ℤ)
  rw [h]
  change _ = (fullProd d m : ℤ)
  simp only [layerDegree, mul_one, he, fullProd, ho, Nat.sub_self, pow_zero, one_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, prod_mul_distrib]
  rw [prod_Icc_succ_top (show 2 ≤ d+1 by omega)]
  simp only [Nat.add_sub_cancel, hl, Nat.cast_zero, add_zero]
  ac_rfl

end P285
#print axioms P285.weighted_layer_product
#print axioms P285.tau_eq_fullProd
#print axioms P285.det_layer_blocks
#print axioms P285.layerBlock_det
#print axioms P285.pathMinor_det
#print axioms P285.quotient_path_det
#print axioms P285.layerDegree_sum
#print axioms P285.weighted_layer_product_Icc
