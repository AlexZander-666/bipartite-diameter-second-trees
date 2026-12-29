import Classes

/-! Diameter after a single deletion in a filled layer graph. -/

open SimpleGraph
namespace P285

variable {V : Type} {f : V → ℕ} {a b : V} {d w i : ℕ}

/-- Fold the exceptional vertex to a twin, retaining the length of every mapped walk. -/
private theorem avoid_vertex (hc : (layerGraph f).Connected)
    (ha : 1 < {z | f z = f a}.ncard) (b : V)
    {x y : V} (hx : x ≠ a) (hy : y ≠ a) :
    ((layerGraph f).deleteEdges {s(a,b)}).Reachable x y ∧
    ((layerGraph f).deleteEdges {s(a,b)}).dist x y ≤ (layerGraph f).dist x y := by
  classical
  obtain ⟨a', ha', hne⟩ := Set.exists_ne_of_one_lt_ncard ha a
  change f a' = f a at ha'
  let g := fun z ↦ if z = a then a' else z
  have hg (z) : f (g z) = f z := by unfold g; split <;> simp_all only
  have hn (z) : g z ≠ a := by unfold g; split <;> assumption
  let F : layerGraph f →g (layerGraph f).deleteEdges {s(a,b)} :=
    ⟨g, by
      intro u v huv
      rw [deleteEdges_adj, layerGraph_adj, hg, hg]
      refine ⟨huv, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      exact fun h ↦ h.elim (fun h ↦ hn _ h.1) (fun h ↦ hn _ h.2)⟩
  have hfx : F x = x := if_neg hx
  have hfy : F y = y := if_neg hy
  have hr := (hc x y).map F
  rw [hfx, hfy] at hr
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have hlen := dist_le (p.map F)
  rw [Walk.length_map, hp, hfx, hfy] at hlen
  exact ⟨hr, hlen⟩

private theorem interior_dist (hd : 4 ≤ d)
    (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1) (hn : ∀ j, 1 ≤ j → j ≤ d+1 → ∃ z, f z = j)
    {t : V} (ht : 2 ≤ f t ∧ f t ≤ d) (y : V) : (layerGraph f).dist t y < d := by
  have hy := hr y
  rcases lt_trichotomy (f t) (f y) with h | h | h
  · rw [(layerGraph_dist_lt hr hn h).2]
    omega
  · by_cases he : t = y
    · rw [he, dist_self]; omega
    rw [(layerGraph_dist_eq (by omega) hr hn h he).2]
    omega
  · rw [dist_comm, (layerGraph_dist_lt hr hn h).2]
    omega

variable [Finite V]

/-- A twin and an unaffected neighbor in an interior layer suffice for a legal deletion. -/
theorem delete_with_twin (hd : 4 ≤ d)
    (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1) (hn : ∀ j, 1 ≤ j → j ≤ d+1 → ∃ z, f z = j)
    (ha : 1 < {z | f z = f a}.ncard) {t : V} (ht : 2 ≤ f t ∧ f t ≤ d)
    (hat : (layerGraph f).Adj a t) (htb : t ≠ b) :
    admissible ((layerGraph f).deleteEdges {s(a,b)}) d := by
  let H := (layerGraph f).deleteEdges {s(a,b)}
  have hle : H ≤ layerGraph f := deleteEdges_le _
  obtain ⟨hc, _, he⟩ := layerGraph_admissible (by omega) hr hn
  have := hc.nonempty
  have hadj : H.Adj a t := by
    refine deleteEdges_adj.mpr ⟨hat, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    exact fun h ↦ h.elim (fun h ↦ htb h.2) (fun h ↦ hat.ne.symm h.2)
  have ha' (y : V) : H.Reachable a y ∧ H.dist a y ≤ d := by
    by_cases hy : y = a
    · subst y
      exact ⟨Reachable.rfl, by simp⟩
    obtain ⟨h1, h2⟩ := avoid_vertex hc ha b hat.ne.symm hy
    have hu : H.dist t y < d := h2.trans_lt (interior_dist hd hr hn ht y)
    refine ⟨hadj.reachable.trans h1, ?_⟩
    exact (hadj.reachable.dist_triangle_left y).trans (by
      rw [dist_eq_one_iff_adj.mpr hadj]; omega)
  have hh : H.Connected :=
    ⟨fun x y ↦ (ha' x).1.symm.trans (ha' y).1⟩
  refine ⟨hh, bipartite_of_le_layerGraph hle, le_antisymm ?_ ?_⟩
  · obtain ⟨x, y, h⟩ := H.exists_dist_eq_diam
    rw [← h]
    by_cases hx : x = a
    · subst x; exact (ha' y).2
    by_cases hy : y = a
    · subst y; rw [dist_comm]; exact (ha' x).2
    exact (avoid_vertex hc ha b hx hy).2.trans
      ((dist_le_diam (connected_iff_ediam_ne_top.mp hc)).trans he.le)
  · exact he.ge.trans (diam_anti_of_ediam_ne_top hle (connected_iff_ediam_ne_top.mp hh))

/-- Each of the four internal interfaces has an endpoint in a wing. -/
theorem delete_wing (hd : 4 ≤ d) (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d)
    (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1)
    (hm : ∀ j, 1 ≤ j → j ≤ d+1 → {z | f z = j}.ncard = sizes w i j false)
    (hwg : f a + 1 = i ∨ i + 1 = f a) (b : V) :
    admissible ((layerGraph f).deleteEdges {s(a,b)}) d := by
  have hwing : 1 < {z | f z = f a}.ncard := by
    rw [hm _ (hr a).1 (hr a).2]
    have h1 : 16 ≤ u w := by unfold u X; omega
    have h2 : 16 ≤ v w := by unfold v X; omega
    simp only [sizes, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  have hmid : 1 < {z | f z = i}.ncard := by
    rw [hm _ (by omega) (by omega)]
    simp [sizes, Y]
    omega
  obtain ⟨t, ht, htb⟩ := Set.exists_ne_of_one_lt_ncard hmid b
  change f t = i at ht
  exact delete_with_twin hd hr (occupied hw hm) hwing (by omega : 2 ≤ f t ∧ f t ≤ d)
    (layerGraph_adj.mpr (by omega)) htb

omit [Finite V] in
private theorem walk_closed {H : SimpleGraph V} {P : V → Prop}
    (h : ∀ x y, H.Adj x y → P x → P y) {x y : V} (p : H.Walk x y) : P x → P y := by
  induction p with
  | nil => exact id
  | cons he _ ih => exact fun hx ↦ ih (h _ _ he hx)

omit [Finite V] in
theorem singleton_bridge (hab : f a + 1 = f b)
    (ha : {z | f z = f a}.ncard = 1) (hb : {z | f z = f b}.ncard = 1) :
    (layerGraph f).IsBridge s(a,b) := by
  have uniq (t : V) (h : {z | f z = f t}.ncard = 1) (x : V) (hx : f x = f t) : x = t := by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h
    have ht : t ∈ {y | f y = f t} := rfl
    have hx' : x ∈ {y | f y = f t} := hx
    rw [hz, Set.mem_singleton_iff] at ht hx'
    exact hx'.trans ht.symm
  rw [isBridge_iff]
  rintro ⟨p⟩
  have h : ∀ x y, ((layerGraph f).deleteEdges {s(a,b)}).Adj x y →
      f x ≤ f a → f y ≤ f a := by
    intro x y hxy hx
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
    rw [layerGraph_adj] at hadj
    by_contra hy
    have hxa := uniq a ha x (by omega)
    have hyb := uniq b hb y (by omega)
    exact hne (by rw [hxa, hyb]; exact Set.mem_singleton _)
  have := walk_closed (P := fun z ↦ f z ≤ f a) h p le_rfl
  omega

/-- For a maximum template, the deletions preserving admissibility are exactly the nonbridges.
Each is incident to a wing vertex, including the two interfaces with singleton layers. -/
theorem delete_first_iff (hd : 4 ≤ d) (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d)
    (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1)
    (hm : ∀ j, 1 ≤ j → j ≤ d+1 → {z | f z = j}.ncard = sizes w i j false)
    (hab : (layerGraph f).Adj a b) :
    (admissible ((layerGraph f).deleteEdges {s(a,b)}) d ↔ ¬(layerGraph f).IsBridge s(a,b)) ∧
    (¬(layerGraph f).IsBridge s(a,b) ↔
      (f a + 1 = i ∨ i + 1 = f a) ∨ (f b + 1 = i ∨ i + 1 = f b)) := by
  have h1 : admissible ((layerGraph f).deleteEdges {s(a,b)}) d →
      ¬(layerGraph f).IsBridge s(a,b) := fun h hbr ↦ (isBridge_iff.mp hbr) (h.1 a b)
  have h2 : ¬(layerGraph f).IsBridge s(a,b) →
      (f a + 1 = i ∨ i + 1 = f a) ∨ (f b + 1 = i ∨ i + 1 = f b) := by
    intro h
    rw [layerGraph_adj] at hab
    by_contra hwg
    have ha : {z | f z = f a}.ncard = 1 := by
      rw [hm _ (hr a).1 (hr a).2]
      unfold sizes
      split_ifs <;> omega
    have hb : {z | f z = f b}.ncard = 1 := by
      rw [hm _ (hr b).1 (hr b).2]
      unfold sizes
      split_ifs <;> omega
    apply h
    rcases hab with h | h
    · exact singleton_bridge h ha hb
    · rw [Sym2.eq_swap]
      exact singleton_bridge h hb ha
  have h3 : ((f a + 1 = i ∨ i + 1 = f a) ∨ (f b + 1 = i ∨ i + 1 = f b)) →
      admissible ((layerGraph f).deleteEdges {s(a,b)}) d := by
    rintro (h | h)
    · exact delete_wing hd hw hi hj hr hm h b
    · rw [Sym2.eq_swap]
      exact delete_wing hd hw hi hj hr hm h a
  exact ⟨⟨h1, h3 ∘ h2⟩, ⟨h2, h1 ∘ h3⟩⟩

theorem delete_legal_of_first {G : SimpleGraph V}
    (hd : 4 ≤ d) (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d)
    (hg : realizes G d w i false) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    admissible (G.deleteEdges {e}) d ↔ ¬G.IsBridge e := by
  obtain ⟨f, hr, hm, ha⟩ := hg
  have hG : G = layerGraph f := by ext x y; exact ha x y
  subst G
  obtain ⟨x, y⟩ := e
  exact (delete_first_iff hd hw hi hj hr hm ((layerGraph f).mem_edgeSet.mp he)).1

end P285

#check P285.delete_with_twin
#print axioms P285.delete_with_twin
#check P285.delete_wing
#print axioms P285.delete_wing
#check P285.singleton_bridge
#print axioms P285.singleton_bridge
#check P285.delete_first_iff
#print axioms P285.delete_first_iff
#check P285.delete_legal_of_first
#print axioms P285.delete_legal_of_first
