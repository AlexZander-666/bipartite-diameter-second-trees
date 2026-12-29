import Count
import Assembly
open SimpleGraph
open scoped Classical
namespace P285
variable {V : Type} [Finite V] {x y : V} {T G : SimpleGraph V}

omit [Finite V] in
theorem change_first (ht : T.IsTree) (hne : x ≠ y) (hn : ¬T.Adj x y) :
    ∃ z, T.Adj x z ∧ ((T.deleteEdges {s(x,z)}) ⊔ edge x y).IsTree := by
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath x y
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ h p =>
    refine ⟨z,h,?_⟩
    have ht' := hp.isTrail.edges_nodup
    rw [Walk.edges_cons,List.nodup_cons] at ht'
    have hr : (T.deleteEdges {s(x,z)}).Reachable z y :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨p,ht'.1⟩
    have hnxy : ¬(T.deleteEdges {s(x,z)}).Reachable x y :=
      fun r ↦ (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic h))
        (r.trans hr.symm)
    refine ⟨?_, IsAcyclic.sup_edge_of_not_reachable hnxy
      (IsAcyclic.anti (deleteEdges_le _) ht.isAcyclic)⟩
    have hconn : (T ⊔ edge x y).Connected := ht.connected.mono le_sup_left
    have n : s(x,y) ≠ s(x,z) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with h'|h'
      · exact hn (h'.2.symm ▸ h)
      · exact hne h'.2.symm
    have nr : ¬(T ⊔ edge x y).IsBridge s(x,z) := by
      rw [isBridge_iff,not_not]
      have a : ((T ⊔ edge x y).deleteEdges {s(x,z)}).Adj x y :=
        deleteEdges_adj.mpr ⟨Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩),n⟩
      exact a.reachable.trans (hr.symm.mono (deleteEdges_mono le_sup_left))
    apply Connected.mono _ (hconn.connected_delete_edge_of_not_isBridge nr)
    rw [deleteEdges_sup]
    exact sup_le_sup le_rfl (deleteEdges_le _)

theorem edge_share (h : G.Adj x y) :
    tau G ≤ (G.neighborSet x).ncard * edgeLoss G s(x,y) := by
  let U := (G.neighborSet x).toFinite.toFinset
  let F := (treeFinset G).filter fun T ↦ s(x,y) ∈ T.edgeSet
  have hc : (G.neighborSet x).ncard = U.card := Set.ncard_eq_toFinset_card _
  rw [hc, ← card_treeFinset]
  change _ ≤ U.card * F.card
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn (fun zt : V × SimpleGraph V ↦
    if zt.1 = y then zt.2 else (zt.2.deleteEdges {s(x,y)}) ⊔ edge x zt.1)
  intro T hT
  obtain ⟨hl,ht⟩ := mem_treeFinset.mp hT
  by_cases hat : T.Adj x y
  · exact ⟨(y,T), Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr h,Finset.mem_filter.mpr ⟨hT,hat⟩⟩, by simp⟩
  obtain ⟨z,hz,hu⟩ := change_first ht h.ne hat
  have hn : z ≠ y := by rintro rfl; contradiction
  let T' := T.deleteEdges {s(x,z)} ⊔ edge x y
  have hlo : T' ≤ G := sup_le ((deleteEdges_le _).trans hl) ((edge_le_iff G).mpr (.inr h))
  have hh : T'.Adj x y := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h.ne⟩)
  refine ⟨(z,T'), Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr (hl hz),
    Finset.mem_filter.mpr ⟨mem_treeFinset.mpr ⟨hlo,hu⟩,hh⟩⟩, ?_⟩
  change (if z = y then T' else T'.deleteEdges {s(x,y)} ⊔ edge x z) = T
  rw [if_neg hn]
  apply edgeSet_inj.mp
  simp only [T',edgeSet_sup,edgeSet_deleteEdges,edgeSet_edge]
  have a : s(x,y) ∉ T.edgeSet := hat
  have b : s(x,z) ∈ T.edgeSet := hz
  have c := T.not_isDiag_of_mem_edgeSet b
  ext e
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff,Sym2.mem_diagSet]
  grind

theorem neighbor_bound {d w : ℕ} {J : Graph d w} (hw : 64 ≤ w)
    (hp : patternAt d w J false) (x : Fin (d+1+w)) : (J.neighborSet x).ncard ≤ w+5 := by
  obtain ⟨i,_,_,f,hr,hc,ha⟩ := hp
  have bound (j : ℕ) : {z | f z = j}.ncard ≤ Y w + 1 := by
    by_cases hj : 1 ≤ j ∧ j ≤ d+1
    · rw [hc j hj.1 hj.2]
      simp only [sizes, Bool.false_eq_true, if_false]
      unfold u v X Y
      split_ifs <;> omega
    · have emp : {z | f z = j} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
        have := hr z
        omega
      simp [emp]
  have incl : J.neighborSet x ⊆ {z | f z = f x - 1} ∪ {z | f z = f x + 1} := by
    intro z hz
    have := (ha x z).mp hz
    change f z = f x - 1 ∨ f z = f x + 1
    omega
  exact (Set.ncard_le_ncard incl).trans ((Set.ncard_union_le ..).trans
    ((Nat.add_le_add (bound _) (bound _)).trans (by unfold Y; omega)))

theorem loss_of_value {d w : ℕ} (hw : 64 ≤ w) (hc : TemplateCount d w) : Loss d w := by
  intro J hp e he
  obtain ⟨x,y⟩ := e
  have ht : tau J = first w := hc J false hp
  have h := (edge_share ((J.mem_edgeSet).mp he)).trans
    (Nat.mul_le_mul_right _ (neighbor_bound hw hp x))
  rw [edgeLoss_eq,ht] at h
  exact h

theorem reduce_two
    (cover : ∀ d w, 4 ≤ d → 64 ≤ w → FullClass d w)
    (value : ∀ d w, 4 ≤ d → 64 ≤ w → TemplateCount d w) : Goal285 :=
  reduce285 cover value fun d w hd hw ↦ loss_of_value hw (value d w hd hw)
end P285
