import Quotient
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp

open Finset SimpleGraph Polynomial
open scoped Classical
namespace P285
noncomputable section

/-- Fraction-free formulation of a logarithmic derivative at 1. -/
def Rate (p : Polynomial ℚ) (a : ℚ) : Prop :=
  (derivative p).eval 1 = p.eval 1 * a

theorem Rate.mul {p q : Polynomial ℚ} {a b : ℚ} (hp : Rate p a) (hq : Rate q b) :
    Rate (p * q) (a+b) := by
  unfold Rate at *
  rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_mul, hp, hq]
  ring

theorem Rate.pow {p : Polynomial ℚ} {a : ℚ} (hp : Rate p a) (n : ℕ) :
    Rate (p ^ n) (n * a) := by
  induction n with
  | zero => simp [Rate]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

theorem Rate.prod {I : Type} (s : Finset I) (p : I → Polynomial ℚ) (a : I → ℚ)
    (h : ∀ i ∈ s, Rate (p i) (a i)) : Rate (∏ i ∈ s, p i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp [Rate]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

def markAt (j i : ℕ) : Polynomial ℚ := if i = j then Polynomial.X else 1

@[simp] theorem markAt_eval (j i : ℕ) : (markAt j i).eval 1 = 1 := by
  unfold markAt
  split <;> simp

theorem markAt_rate (m : ℕ → ℕ) (j i : ℕ) :
    Rate (m i * markAt j i) (if i = j then 1 else 0) := by
  by_cases h : i = j <;> simp [Rate, markAt, h, derivative_mul]

def Dunit (m : ℕ → ℕ) (i : ℕ) : ℚ := m (i-1) + (m (i+1) : ℚ)

theorem markAt_degree_eval (m : ℕ → ℕ) (j i : ℕ) :
    (layerDegree m (markAt j) i).eval 1 = Dunit m i := by
  simp [layerDegree, Dunit]

theorem markAt_degree_rate (m : ℕ → ℕ) (j i : ℕ) (hj : 1 ≤ j) (h : Dunit m i ≠ 0) :
    Rate (layerDegree m (markAt j) i)
      ((if i = j then (m (j+1) : ℚ) / Dunit m j else 0) +
       (if i = j+1 then (m j : ℚ) / Dunit m (j+1) else 0)) := by
  rw [Rate, markAt_degree_eval]
  by_cases he : i = j
  · subst i
    simp [layerDegree, markAt, show j-1 ≠ j by omega, derivative_mul, mul_div_cancel₀ _ h]
  by_cases he' : i = j+1
  · subst i
    simp [layerDegree, markAt, derivative_mul, mul_div_cancel₀ _ h]
  simp [layerDegree, markAt, he, he', show i-1 ≠ j by omega]

variable {m : ℕ → ℕ} {d j : ℕ}

theorem Dunit_ne (hj : 1 ≤ j) (hu : j ≤ d)
    (hp : ∀ i, 1 ≤ i → i ≤ d+1 → 1 ≤ m i) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ d+1) :
    Dunit m i ≠ 0 := by
  unfold Dunit
  by_cases he : i = 1
  · have h := hp (i+1) (by omega) (by omega)
    positivity
  · have h := hp (i-1) (by omega) (by omega)
    positivity

def interfaceRate (m : ℕ → ℕ) (j : ℕ) : ℚ :=
  ((m j - 1 : ℕ) : ℚ) * ((m (j+1) : ℚ) / Dunit m j) +
  ((m (j+1) - 1 : ℕ) : ℚ) * ((m j : ℚ) / Dunit m (j+1)) + 1

theorem markAt_product_rate (hj : 1 ≤ j) (hu : j ≤ d) (ho : m 1 = 1)
    (hp : ∀ i, 1 ≤ i → i ≤ d+1 → 1 ≤ m i) :
    Rate ((∏ i ∈ Icc 2 (d+1), layerDegree m (markAt j) i ^ (m i - 1)) *
      ∏ i ∈ Icc 1 d, (m i : Polynomial ℚ) * markAt j i) (interfaceRate m j) := by
  have he : (∏ i ∈ Icc 2 (d+1), layerDegree m (markAt j) i ^ (m i - 1)) =
      ∏ i ∈ Icc 1 (d+1), layerDegree m (markAt j) i ^ (m i - 1) := by
    refine prod_subset (fun i hi => mem_Icc.mpr (by have := mem_Icc.mp hi; omega)) ?_
    intro i hi hn
    simp only [mem_Icc] at hi hn
    rw [show i = 1 by omega, ho, Nat.sub_self, pow_zero]
  rw [he, interfaceRate]
  apply Rate.mul
  · have H := Rate.prod (Icc 1 (d+1)) (fun i =>
        layerDegree m (markAt j) i ^ (m i - 1))
        (fun i => ((m i - 1 : ℕ) : ℚ) *
          ((if i = j then (m (j+1) : ℚ) / Dunit m j else 0) +
           (if i = j+1 then (m j : ℚ) / Dunit m (j+1) else 0)))
        (fun i hi => (markAt_degree_rate m j i hj
          (Dunit_ne hj hu hp i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)).pow _)
    simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
      show j ∈ Icc 1 (d+1) by simp; omega,
      show j+1 ∈ Icc 1 (d+1) by simp; omega, if_true] at H
    exact H
  · have H := Rate.prod (Icc 1 d) (fun i => (m i : Polynomial ℚ) * markAt j i)
      (fun i => if i = j then 1 else 0) (fun i _ => markAt_rate m j i)
    rwa [sum_ite_eq', if_pos (mem_Icc.mpr ⟨hj, hu⟩)] at H

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ}

def interfaceEdges (f : V → ℕ) (j : ℕ) : Finset (Sym2 V) :=
  ((univ.filter fun x => f x = j) ×ˢ
   (univ.filter fun y => f y = j + 1)).image (fun p => s(p.1,p.2))

theorem interfaceEdges_card (f : V → ℕ) (j : ℕ) :
    (interfaceEdges f j).card = layerSize f j * layerSize f (j+1) := by
  unfold interfaceEdges
  rw [card_image_of_injOn, card_product, layer_card (m := layerSize f) (fun _ => rfl),
    layer_card (m := layerSize f) (fun _ => rfl)]
  intro x hx y hy he
  simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and] at hx hy
  rcases Sym2.eq_iff.mp he with h | h
  · exact Prod.ext h.1 h.2
  · have := congrArg f h.1
    omega

theorem interfaceEdges_mem {x y : V} (h : f x + 1 = f y) :
    s(x,y) ∈ interfaceEdges f j ↔ f x = j := by
  constructor
  · intro he
    obtain ⟨⟨a,b⟩, hp, he⟩ := mem_image.mp he
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.mp he with h' | h'
    · exact (congrArg f h'.1).symm.trans hp.1
    · have hya : f y = j := (congrArg f (show a = y from h'.1)).symm.trans hp.1
      have hxb : f x = j+1 := (congrArg f (show b = x from h'.2)).symm.trans hp.2
      omega
  · intro hx
    exact mem_image.mpr ⟨(x,y), by simp [hx, ← h], rfl⟩

theorem interfaceEdges_orbit
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    {x y : V} (hx : f x = j) (hy : f y = j+1) :
    ∀ e ∈ interfaceEdges f j, ∃ φ : G ≃g G, (s(x,y)).map φ = e := by
  intro e he
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp he
  simp only [mem_product, mem_filter, mem_univ, true_and] at hp
  exact consecutiveLayerOrbit ha (by omega) (hx.trans hp.1.symm) (hy.trans hp.2.symm)




def markedTreeSum {W : Type} [Finite W] (G : SimpleGraph W) (C : Finset (Sym2 W)) : Polynomial ℚ :=
  ∑ T ∈ treeFinset G, Polynomial.X ^ (C ∩ treeEdges T).card


omit [DecidableEq V] in
theorem markedTreeSum_eval (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    (markedTreeSum G C).eval 1 = (tau G : ℚ) := by
  simp [markedTreeSum, eval_finsetSum]

omit [DecidableEq V] in
theorem markedTreeSum_derivative (G : SimpleGraph V) (C : Finset (Sym2 V)) (e : Sym2 V)
    (h : ∀ f ∈ C, ∃ φ : G ≃g G, e.map φ = f) :
    (derivative (markedTreeSum G C)).eval 1 =
      (C.card : ℚ) * (edgeLoss G e : ℚ) := by
  rw [edgeLoss_eq, ← Nat.cast_mul, class_edgeLoss G C e h]
  simp [markedTreeSum, map_sum, eval_finsetSum, derivative_pow, Nat.cast_sum]

theorem markedTreeSum_rate {k : ℕ} (hj : 1 ≤ j) (hu : j ≤ d)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ValidProfile d k (layerSize f)) :
    Rate (markedTreeSum G (interfaceEdges f j)) (interfaceRate (layerSize f) j) := by
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp (show {x | f x = 1}.ncard = 1 from hm.1)
  have hr' (x : V) : f x = 1 ↔ x = r := by
    change x ∈ {x | f x = 1} ↔ _
    rw [hr, Set.mem_singleton_iff]
  let C := interfaceEdges f j
  let w : Sym2 V → Polynomial ℚ := fun e => if e ∈ C then Polynomial.X else 1
  have hw (x y : V) (h : f x + 1 = f y) : w s(x,y) = markAt j (f x) := by
    simp [w, C, interfaceEdges_mem h, markAt]
  have hd (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ d+1) :
      layerDegree (layerSize f) (markAt j) i ≠ 0 := by
    intro h0
    apply Dunit_ne hj hu hm.2.1 i (by omega) hi'
    rw [← markAt_degree_eval _ j, h0, eval_zero]
  have he : markedTreeSum G C = weightedTrees G w := by
    refine Eq.trans (weightedTrees_class G C (Polynomial.X : Polynomial ℚ)).symm ?_
    apply congrArg (weightedTrees G)
    funext e
    by_cases he : e ∈ C <;> simp [he, w]
  rw [he, weighted_layer_product_Icc r hr' hf ha (fun _ => rfl)
    (fun i hi hi' => hm.2.1 i (by omega) hi') hw hd]
  exact markAt_product_rate hj hu hm.1 hm.2.1

theorem interface_loss_count {k : ℕ} (hj : 1 ≤ j) (hu : j ≤ d)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ValidProfile d k (layerSize f))
    {x y : V} (hx : f x = j) (hy : f y = j+1) :
    (layerSize f j : ℚ) * (layerSize f (j+1) : ℚ) * (edgeLoss G s(x,y) : ℚ) =
      (tau G : ℚ) * interfaceRate (layerSize f) j := by
  have h := markedTreeSum_rate hj hu hf ha hm
  rwa [Rate, markedTreeSum_derivative G _ _ (interfaceEdges_orbit ha hx hy),
    markedTreeSum_eval, interfaceEdges_card, Nat.cast_mul] at h


def deletionRatio (m : ℕ → ℕ) (j : ℕ) : ℚ :=
  1 / ((m j : ℚ) * (m (j+1) : ℚ)) +
    ((m j - 1 : ℕ) : ℚ) / ((m j : ℚ) * Dunit m j) +
    ((m (j+1) - 1 : ℕ) : ℚ) / ((m (j+1) : ℚ) * Dunit m (j+1))

theorem deletionRatio_mul (hj : 1 ≤ j) (hu : j ≤ d)
    (hp : ∀ i, 1 ≤ i → i ≤ d+1 → 1 ≤ m i) :
    (m j : ℚ) * (m (j+1) : ℚ) * deletionRatio m j = interfaceRate m j := by
  have h0 := hp j hj (by omega)
  have h1 := hp (j+1) (by omega) (by omega)
  have h2 := Dunit_ne hj hu hp j hj (by omega)
  have h3 := Dunit_ne hj hu hp (j+1) (by omega) (by omega)
  have h4 : (m j : ℚ) ≠ 0 := by positivity
  have h5 : (m (j+1) : ℚ) ≠ 0 := by positivity
  unfold deletionRatio interfaceRate
  field_simp
  ring

omit [DecidableEq V] in
theorem tau_pos_of_profile {k : ℕ} (hd : 1 ≤ d)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ValidProfile d k (layerSize f)) : 0 < tau G := by
  rw [tau_eq_fullProd hd hf ha hm, fullProd, hm.1, Nat.sub_self, pow_zero, one_mul]
  have hp := hm.2.1
  apply Nat.mul_pos
  · apply prod_pos
    intro i hi
    have := mem_Icc.mp hi
    exact Nat.mul_pos (hp i (by omega) (by omega))
      (pow_pos (Nat.add_pos_left (hp (i-1) (by omega) (by omega)) _) _)
  · exact pow_pos (hp d hd (by omega)) _

/-- Equation (14) for arbitrary positive-size consecutive layers with a singleton root. -/
theorem interface_loss_ratio {k : ℕ} (hj : 1 ≤ j) (hu : j ≤ d)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ValidProfile d k (layerSize f))
    {x y : V} (hx : f x = j) (hy : f y = j+1) :
    1 - (tau (G.deleteEdges {s(x,y)}) : ℚ) / (tau G : ℚ) =
      deletionRatio (layerSize f) j := by
  have h := interface_loss_count hj hu hf ha hm hx hy
  have h0 := hm.2.1 j hj (by omega)
  have h1 := hm.2.1 (j+1) (by omega) (by omega)
  have hs : (layerSize f j : ℚ) * (layerSize f (j+1) : ℚ) ≠ 0 := by positivity
  have ht := tau_pos_of_profile (hj.trans hu) hf ha hm
  have ht' : (tau G : ℚ) ≠ 0 := by positivity
  have he : (tau (G.deleteEdges {s(x,y)}) : ℚ) + (edgeLoss G s(x,y) : ℚ) = tau G := by
    rw [← Nat.cast_add, tau_deleteEdge_add_loss]
  calc
    _ = (edgeLoss G s(x,y) : ℚ) / tau G := by
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, he, div_self ht']
    _ = _ := by
      apply (div_eq_iff ht').mpr
      apply mul_left_cancel₀ hs
      rw [h, ← mul_assoc, deletionRatio_mul hj hu hm.2.1, mul_comm]

theorem interface_bridge_loss {k : ℕ} (hj : 1 ≤ j) (hu : j ≤ d)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (ha : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    (hm : ValidProfile d k (layerSize f))
    {x y : V} (hx : f x = j) (hy : f y = j+1)
    (hs : layerSize f j = 1) (ht : layerSize f (j+1) = 1) :
    tau (G.deleteEdges {s(x,y)}) = 0 := by
  have h := interface_loss_count hj hu hf ha hm hx hy
  simp [interfaceRate, hs, ht] at h
  have ha' := tau_deleteEdge_add_loss G s(x,y)
  omega

end
end P285
#print axioms P285.interface_loss_count
#print axioms P285.interface_loss_ratio
#print axioms P285.interface_bridge_loss
#print axioms P285.markAt_product_rate
#print axioms P285.interfaceEdges_card
#print axioms P285.markedTreeSum_rate
#print axioms P285.deletionRatio_mul
#print axioms P285.tau_pos_of_profile
