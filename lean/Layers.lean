import Domain

/-! Distance layers from an endpoint of a diameter, and their saturation. -/

open SimpleGraph
namespace P285
variable {V : Type} {G H : SimpleGraph V} {d : ℕ} {f : V → ℕ}

/-- The complete graph between consecutive layers, with no other edges. -/
def layerGraph (f : V → ℕ) : SimpleGraph V where
  Adj x y := f x + 1 = f y ∨ f y + 1 = f x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem layerGraph_adj {x y : V} :
    (layerGraph f).Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x := Iff.rfl

theorem bipartite_of_le_layerGraph (h : H ≤ layerGraph f) : H.IsBipartite := by
  refine ⟨Coloring.mk (fun x ↦ (⟨f x % 2, by omega⟩ : Fin 2)) ?_⟩
  intro x y hxy he
  have := layerGraph_adj.mp (h hxy)
  have hh : f x % 2 = f y % 2 := congrArg Fin.val he
  omega

private theorem color_walk (c : G.Coloring (Fin 2)) {x y : V} (p : G.Walk x y) :
    c x = c y ↔ p.length % 2 = 0 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := c.valid h
    rw [Walk.length_cons]
    omega

theorem le_distance_layers (hc : G.Connected) (hb : G.IsBipartite) (s : V) :
    G ≤ layerGraph (fun x ↦ G.dist s x + 1) := by
  obtain ⟨c⟩ := hb
  intro x y hxy
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s x
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist s y
  have hx := color_walk c p
  have hy := color_walk c q
  have hn := c.valid hxy
  have hl := hxy.reachable.dist_triangle_right s
  have hr := hxy.symm.reachable.dist_triangle_right s
  rw [dist_eq_one_iff_adj.mpr hxy] at hl
  rw [dist_eq_one_iff_adj.mpr hxy.symm] at hr
  simp only [layerGraph_adj]
  omega

theorem label_le_walk_length (h : H ≤ layerGraph f) {x y : V} (p : H.Walk x y) :
    f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | cons he p ih =>
    have := layerGraph_adj.mp (h he)
    rw [Walk.length_cons]
    omega

theorem label_le_dist (h : H ≤ layerGraph f) {x y : V} (hr : H.Reachable x y) :
    f y ≤ f x + H.dist x y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  exact label_le_walk_length h p

variable [Finite V]

theorem admissible_between_layers (hc : G.Connected) (hd : G.diam = d)
    (hl : G ≤ H) (hu : H ≤ layerGraph f) {s t : V} (hs : f s = 1) (ht : f t = d+1) :
    admissible H d := by
  have := hc.nonempty
  have hh := hc.mono hl
  refine ⟨hh, bipartite_of_le_layerGraph hu, le_antisymm ?_ ?_⟩
  · exact (diam_anti_of_ediam_ne_top hl (connected_iff_ediam_ne_top.mp hc)).trans hd.le
  · have h₁ := label_le_dist hu (hh s t)
    have h₂ := dist_le_diam (u := s) (v := t) (connected_iff_ediam_ne_top.mp hh)
    omega

/-- Each intermediate graph, up to and including saturation, retains the diameter. -/
theorem exists_layers (h : admissible G d) :
    ∃ f : V → ℕ, (∀ x, 1 ≤ f x ∧ f x ≤ d+1) ∧
      {x | f x = 1}.ncard = 1 ∧
      (∀ j, 1 ≤ j → j ≤ d+1 → ∃ x, f x = j) ∧
      G ≤ layerGraph f ∧ (∀ H, G ≤ H → H ≤ layerGraph f → admissible H d) := by
  obtain ⟨hc, hb, hd⟩ := h
  have := hc.nonempty
  obtain ⟨s, t, hst⟩ := G.exists_dist_eq_diam
  refine ⟨fun x ↦ G.dist s x + 1, ?_, ?_, ?_, le_distance_layers hc hb s, ?_⟩
  · intro x
    have := dist_le_diam (u := s) (v := x) (connected_iff_ediam_ne_top.mp hc)
    change 1 ≤ G.dist s x + 1 ∧ G.dist s x + 1 ≤ d+1
    omega
  · have he : {x | G.dist s x + 1 = 1} = {s} := by
      ext x
      simp [hc.dist_eq_zero_iff, eq_comm]
    rw [he, Set.ncard_singleton]
  · intro j hj hj'
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s t
    refine ⟨p.getVert (j-1), ?_⟩
    change G.dist s (p.getVert (j-1)) + 1 = j
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take (j-1)), Walk.take_length,
      inf_eq_left.mpr (show j-1 ≤ p.length by omega)]
    omega
  · intro H hl hu
    exact admissible_between_layers hc hd hl hu (s := s) (t := t) (by simp) (by simp [hst, hd])

section Full
variable (hd : 2 ≤ d) (hr : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
  (hn : ∀ j, 1 ≤ j → j ≤ d+1 → ∃ x, f x = j)

include hr hn
omit [Finite V] in
theorem layerGraph_dist_lt {x y : V} (hxy : f x < f y) :
    (layerGraph f).Reachable x y ∧ (layerGraph f).dist x y = f y - f x := by
  have hx := hr x
  have hy := hr y
  obtain ⟨k, hk⟩ : ∃ k, f y = f x + k + 1 := ⟨f y - f x - 1, by omega⟩
  clear hxy
  induction k generalizing y with
  | zero =>
    have h : (layerGraph f).Adj x y := Or.inl (by omega)
    exact ⟨h.reachable, by rw [dist_eq_one_iff_adj.mpr h]; omega⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := hn (f x + k + 1) (by omega) (by omega)
    obtain ⟨h₁, h₂⟩ := ih (hr z) hz
    have h : (layerGraph f).Adj z y := Or.inl (by omega)
    have hl := h₁.trans h.reachable
    refine ⟨hl, ?_⟩
    have ha := label_le_dist (f := f) le_rfl hl
    have hb := h₁.dist_triangle_left y
    rw [dist_eq_one_iff_adj.mpr h] at hb
    omega

include hd
omit [Finite V] in
theorem layerGraph_dist_eq {x y : V} (hxy : f x = f y) (hne : x ≠ y) :
    (layerGraph f).Reachable x y ∧ (layerGraph f).dist x y = 2 := by
  have hx := hr x
  obtain ⟨z, hz⟩ : ∃ z, f x + 1 = f z ∨ f z + 1 = f x := by
    by_cases h : f x = 1
    · obtain ⟨z, hz⟩ := hn 2 (by omega) (by omega)
      exact ⟨z, Or.inl (by omega)⟩
    · obtain ⟨z, hz⟩ := hn (f x - 1) (by omega) (by omega)
      exact ⟨z, Or.inr (by omega)⟩
  have a := layerGraph_adj.mpr hz
  have b : (layerGraph f).Adj z y := layerGraph_adj.mpr (by omega)
  have hc := a.reachable.trans b.reachable
  refine ⟨hc, ?_⟩
  have hl := hc.one_lt_dist_of_ne_of_not_adj hne (by rw [layerGraph_adj]; omega)
  have hu := a.reachable.dist_triangle_left y
  rw [dist_eq_one_iff_adj.mpr a, dist_eq_one_iff_adj.mpr b] at hu
  omega

/-- Filled consecutive layers have the specified diameter, even with nonsingleton end layers. -/
theorem layerGraph_admissible : admissible (layerGraph f) d := by
  obtain ⟨s, hs⟩ := hn 1 le_rfl (by omega)
  obtain ⟨t, ht⟩ := hn (d+1) (by omega) le_rfl
  have := (show Nonempty V from ⟨s⟩)
  have haux : ∀ x y, (layerGraph f).Reachable x y ∧ (layerGraph f).dist x y ≤ d := by
    intro x y
    have hx := hr x
    have hy := hr y
    rcases lt_trichotomy (f x) (f y) with h | h | h
    · obtain ⟨ha, hb⟩ := layerGraph_dist_lt hr hn h
      exact ⟨ha, by omega⟩
    · by_cases hne : x = y
      · subst y
        exact ⟨Reachable.rfl, by simp⟩
      obtain ⟨ha, hb⟩ := layerGraph_dist_eq hd hr hn h hne
      exact ⟨ha, hb.le.trans hd⟩
    · obtain ⟨ha, hb⟩ := layerGraph_dist_lt hr hn h
      exact ⟨ha.symm, by rw [dist_comm, hb]; omega⟩
  have hc : (layerGraph f).Connected := ⟨fun x y ↦ (haux x y).1⟩
  refine ⟨hc, bipartite_of_le_layerGraph (f := f) le_rfl, le_antisymm ?_ ?_⟩
  · obtain ⟨x, y, h⟩ := (layerGraph f).exists_dist_eq_diam
    exact h.ge.trans (haux x y).2
  · have hl := label_le_dist (f := f) le_rfl (hc s t)
    have hu := dist_le_diam (u := s) (v := t) (connected_iff_ediam_ne_top.mp hc)
    omega

end Full
end P285
