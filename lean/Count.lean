import Domain

open SimpleGraph
namespace P285
noncomputable section
open scoped Classical

variable {V : Type} [Finite V]

def treeFinset (G : SimpleGraph V) : Finset (SimpleGraph V) :=
  (trees G).toFinite.toFinset

def treeEdges (T : SimpleGraph V) : Finset (Sym2 V) :=
  T.edgeSet.toFinite.toFinset

@[simp] theorem mem_treeFinset {G T : SimpleGraph V} :
    T ∈ treeFinset G ↔ T ≤ G ∧ T.IsTree :=
  Set.Finite.mem_toFinset _

@[simp] theorem mem_treeEdges {T : SimpleGraph V} {e : Sym2 V} :
    e ∈ treeEdges T ↔ e ∈ T.edgeSet :=
  Set.Finite.mem_toFinset _

@[simp] theorem card_treeFinset (G : SimpleGraph V) :
    (treeFinset G).card = tau G :=
  (Set.ncard_eq_toFinset_card (trees G)).symm

theorem treeFinset_deleteEdge (G : SimpleGraph V) (e : Sym2 V) :
    treeFinset (G.deleteEdges {e}) = (treeFinset G).filter (fun T => e ∉ T.edgeSet) := by
  ext T
  rw [mem_treeFinset, Finset.mem_filter, mem_treeFinset, ← edgeSet_subset_edgeSet,
    edgeSet_deleteEdges, ← edgeSet_subset_edgeSet]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨⟨fun _ hm => (h hm).1, ht⟩, fun he => (h he).2 rfl⟩
  · rintro ⟨⟨h, ht⟩, he⟩
    exact ⟨fun f hf => ⟨h hf, fun hfe => he ((show f = e from hfe) ▸ hf)⟩, ht⟩

def edgeLoss (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  ((treeFinset G).filter (fun T => e ∈ T.edgeSet)).card

theorem tau_deleteEdge_add_loss (G : SimpleGraph V) (e : Sym2 V) :
    tau (G.deleteEdges {e}) + edgeLoss G e = tau G := by
  rw [← card_treeFinset, treeFinset_deleteEdge, edgeLoss, add_comm,
    Finset.card_filter_add_card_filter_not, card_treeFinset]

theorem edgeLoss_eq (G : SimpleGraph V) (e : Sym2 V) :
    edgeLoss G e = tau G - tau (G.deleteEdges {e}) := by
  rw [← tau_deleteEdge_add_loss G e, Nat.add_sub_cancel_left]

theorem edgeLoss_pos {G : SimpleGraph V} (h : G.Connected) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : 0 < edgeLoss G e := by
  rw [edgeLoss_eq]
  apply Nat.sub_pos_of_lt
  apply tau_strict _ h
  exact ⟨edgeSet_subset_edgeSet.mp (by rw [edgeSet_deleteEdges]; exact Set.sdiff_subset),
    fun hle => by
      have hm := edgeSet_subset_edgeSet.mpr hle he
      rw [edgeSet_deleteEdges] at hm
      exact hm.2 rfl⟩

variable {R : Type} [CommSemiring R]

def weightedTrees (G : SimpleGraph V) (w : Sym2 V → R) : R :=
  ∑ T ∈ treeFinset G, ∏ e ∈ treeEdges T, w e

@[simp] theorem weightedTrees_one (G : SimpleGraph V) :
    weightedTrees G (fun _ => (1 : R)) = (tau G : R) := by
  simp [weightedTrees]

theorem weightedTrees_single (G : SimpleGraph V) (e : Sym2 V) (x : R) :
    weightedTrees G (fun f => if f = e then x else 1) =
      (tau (G.deleteEdges {e}) : R) + (edgeLoss G e : R) * x := by
  unfold weightedTrees
  calc
    _ = ∑ T ∈ treeFinset G, if e ∈ T.edgeSet then x else 1 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases he : e ∈ T.edgeSet
      · rw [if_pos he, Finset.prod_eq_single e]
        · simp
        · exact fun f _ hfe => if_neg hfe
        · exact fun h => (h (mem_treeEdges.mpr he)).elim
      · rw [if_neg he]
        exact Finset.prod_eq_one fun f hf =>
          if_neg (fun hfe : f = e => he (hfe ▸ mem_treeEdges.mp hf))
    _ = _ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, add_comm, ← treeFinset_deleteEdge, card_treeFinset, edgeLoss]

theorem sum_edgeLoss (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    ∑ e ∈ C, edgeLoss G e = ∑ T ∈ treeFinset G, (C ∩ treeEdges T).card := by
  simp only [edgeLoss, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  simp

theorem weightedTrees_class (G : SimpleGraph V) (C : Finset (Sym2 V)) (x : R) :
    weightedTrees G (fun e => if e ∈ C then x else 1) =
      ∑ T ∈ treeFinset G, x ^ (C ∩ treeEdges T).card := by
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.inter_comm]

variable {W : Type} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem edgeLoss_le_of_iso (φ : G ≃g H) (e : Sym2 V) :
    edgeLoss G e ≤ edgeLoss H (e.map φ) := by
  apply Finset.card_le_card_of_injOn (SimpleGraph.map φ.toEquiv.toEmbedding)
  · intro T ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_treeFinset] at ht ⊢
    refine ⟨⟨?_, (Iso.map φ.toEquiv T).isTree_iff.mp ht.1.2⟩,
      (Iso.map φ.toEquiv T).map_mem_edgeSet_iff.mpr ht.2⟩
    exact (map_le_iff_le_comap φ.toEquiv.toEmbedding T H).mpr
      (fun _ _ h => φ.map_adj_iff.mpr (ht.1.1 h))
  · exact (map_injective φ.toEquiv.toEmbedding).injOn

theorem edgeLoss_iso (φ : G ≃g H) (e : Sym2 V) :
    edgeLoss G e = edgeLoss H (e.map φ) := by
  apply le_antisymm (edgeLoss_le_of_iso φ e)
  have h : (e.map φ).map φ.symm = e := by
    induction e using Sym2.ind with
    | _ a b => simp
  simpa only [h] using edgeLoss_le_of_iso φ.symm (e.map φ)

theorem class_edgeLoss (G : SimpleGraph V) (C : Finset (Sym2 V)) (e : Sym2 V)
    (h : ∀ f ∈ C, ∃ φ : G ≃g G, e.map φ = f) :
    C.card * (tau G - tau (G.deleteEdges {e})) =
      ∑ T ∈ treeFinset G, (C ∩ treeEdges T).card := by
  rw [← sum_edgeLoss, ← edgeLoss_eq]
  symm
  apply Finset.sum_const_nat
  intro f hf
  obtain ⟨φ, rfl⟩ := h f hf
  exact (edgeLoss_iso φ e).symm

/-- Exact first-order specialization in any semiring with a square-zero increment. -/
theorem weightedTrees_class_firstOrder (G : SimpleGraph V) (C : Finset (Sym2 V))
    (z : R) (hz : z * z = 0) :
    weightedTrees G (fun e => if e ∈ C then 1 + z else 1) =
      (tau G : R) + ((∑ e ∈ C, edgeLoss G e : ℕ) : R) * z := by
  have hpow (n : ℕ) : (1 + z) ^ n = 1 + (n : R) * z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, mul_assoc, hz,
        mul_zero, add_zero, Nat.cast_succ, add_mul, one_mul, add_assoc]
  rw [weightedTrees_class, sum_edgeLoss]
  simp_rw [hpow]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_treeFinset, ← Finset.sum_mul, Nat.cast_sum]

theorem weightedTrees_orbit_firstOrder (G : SimpleGraph V) (C : Finset (Sym2 V))
    (e : Sym2 V) (h : ∀ f ∈ C, ∃ φ : G ≃g G, e.map φ = f) (z : R) (hz : z * z = 0) :
    weightedTrees G (fun f => if f ∈ C then 1 + z else 1) =
      (tau G : R) + ((C.card * (tau G - tau (G.deleteEdges {e})) : ℕ) : R) * z := by
  rw [weightedTrees_class_firstOrder G C z hz, sum_edgeLoss, class_edgeLoss G C e h]

omit [Finite V] in
/-- Ordered endpoints in the same two consecutive layers can be matched simultaneously. -/
theorem consecutiveLayerOrbit {f : V → ℕ}
    (hadj : ∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)
    {a b c d : V} (hab : f a + 1 = f b) (hac : f a = f c) (hbd : f b = f d) :
    ∃ φ : G ≃g G, (s(a,b)).map φ = s(c,d) := by
  have hs (u v : V) (huv : f u = f v) (x : V) : f (Equiv.swap u v x) = f x := by
    by_cases hx : x = u
    · subst x; simp [huv]
    by_cases hy : x = v
    · subst x; simp [huv]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  let p := (Equiv.swap a c).trans (Equiv.swap b d)
  have hp (x : V) : f (p x) = f x := by
    exact (hs b d hbd _).trans (hs a c hac x)
  have hrel : ∀ x y, G.Adj (p x) (p y) ↔ G.Adj x y := by
    intro x y
    rw [hadj, hadj, hp, hp]
  let φ : G ≃g G := ⟨p, fun {x y} => hrel x y⟩
  refine ⟨φ, ?_⟩
  have hba : b ≠ a := fun h => by have := congrArg f h; omega
  have hbc : b ≠ c := fun h => by have := congrArg f h; omega
  have hcd : c ≠ d := fun h => by have := congrArg f h; omega
  change s(p a, p b) = s(c,d)
  simp only [p, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hba hbc, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd]

end
end P285
#print axioms P285.weightedTrees_one
#print axioms P285.weightedTrees_single
#print axioms P285.tau_deleteEdge_add_loss
#print axioms P285.edgeLoss_pos
#print axioms P285.weightedTrees_class
#print axioms P285.class_edgeLoss
#print axioms P285.weightedTrees_orbit_firstOrder
#print axioms P285.consecutiveLayerOrbit
#print axioms P285.edgeLoss_eq
#print axioms P285.sum_edgeLoss
#print axioms P285.edgeLoss_iso
#print axioms P285.weightedTrees_class_firstOrder
