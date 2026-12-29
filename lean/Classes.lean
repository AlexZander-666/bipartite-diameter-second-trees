import Layers
open SimpleGraph
namespace P285
variable {V : Type} [Finite V] {d w i j : ℕ} {G H : SimpleGraph V}
theorem same_template {b : Bool} (hg : realizes G d w i b) (hh : realizes H d w i b) :
    Nonempty (G ≃g H) := by
  obtain ⟨f,fr,fc,fa⟩ := hg
  obtain ⟨g,gr,gc,ga⟩ := hh
  have hf : ∀ k, Nonempty ({x // f x = k} ≃ {y // g y = k}) := by
    intro k
    rw [← Finite.card_eq]
    change Nat.card (↥({x | f x = k} : Set V)) = Nat.card (↥({y | g y = k} : Set V))
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    by_cases h : 1 ≤ k ∧ k ≤ d+1
    · rw [fc k h.1 h.2, gc k h.1 h.2]
    · congr 1
      ext x
      have := fr x
      have := gr x
      simp only [Set.mem_ofPred_eq]
      omega
  let e := fun k ↦ Classical.choice (hf k)
  refine ⟨⟨Equiv.ofFiberEquiv e, ?_⟩⟩
  intro x y
  simp only [ga, fa, Equiv.ofFiberEquiv_map e]

theorem occupied {f : V → ℕ} {b : Bool} (hw : 64 ≤ w)
    (hc : ∀ k, 1 ≤ k → k ≤ d+1 → {x | f x = k}.ncard = sizes w i k b) :
    ∀ k, 1 ≤ k → k ≤ d+1 → ∃ x, f x = k := by
  intro k lo hi
  change Set.Nonempty {x | f x = k}
  rw [← Set.ncard_pos, hc k lo hi]
  have : 16 ≤ u w := by unfold u X; omega
  unfold sizes
  split_ifs <;> omega

omit [Finite V] in
theorem label_rigidity {f g : V → ℕ} (hd : 4 ≤ d)
    (fr : ∀ x, 1 ≤ f x ∧ f x ≤ d+1)
    (gr : ∀ x, 1 ≤ g x ∧ g x ≤ d+1)
    (fn : ∀ k, 1 ≤ k → k ≤ d+1 → ∃ x, f x = k)
    (gn : ∀ k, 1 ≤ k → k ≤ d+1 → ∃ x, g x = k)
    (h1 : {x | f x = 1}.ncard = 1) (h2 : {x | f x = d+1}.ncard = 1)
    (he : layerGraph f = layerGraph g) :
    (∀ x, g x = f x) ∨ (∀ x, g x + f x = d+2) := by
  obtain ⟨s,hs⟩ := fn 1 le_rfl (by omega)
  obtain ⟨t,ht⟩ := fn (d+1) (by omega) le_rfl
  have hst : f s < f t := by omega
  have hdist := (layerGraph_dist_lt fr fn hst).2
  rw [he] at hdist
  have ends : (g s = 1 ∧ g t = d+1) ∨ (g s = d+1 ∧ g t = 1) := by
    have := gr s
    have := gr t
    rcases lt_trichotomy (g s) (g t) with h|h|h
    · have := (layerGraph_dist_lt gr gn h).2
      omega
    · have := (layerGraph_dist_eq (by omega : 2 ≤ d) gr gn h (by intro h; subst t; omega)).2
      omega
    · rw [dist_comm] at hdist
      have := (layerGraph_dist_lt gr gn h).2
      omega
  have aux (x : V) : (g s = 1 → g x = f x) ∧ (g s = d+1 → g x + f x = d+2) := by
    have := fr x
    have := gr x
    have unique (k : ℕ) (y : V) (hy : f y = k) (hn : {x | f x = k}.ncard = 1)
        (h : f x = k) : g x = g y := by
      obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp hn
      have hx : x ∈ {x | f x = k} := h
      have hy' : y ∈ {x | f x = k} := hy
      rw [hz,Set.mem_singleton_iff] at hx hy'
      rw [hx,hy']
    have l := unique 1 s hs h1
    have r := unique (d+1) t ht h2
    have a : f x = 1 ∨ (g x ≤ g s + (f x - 1) ∧ g s ≤ g x + (f x - 1)) := by
      by_cases h : f x = 1
      · exact .inl h
      obtain ⟨r,hr⟩ := layerGraph_dist_lt fr fn (show f s < f x by omega)
      rw [he,hs] at hr
      rw [he] at r
      have := label_le_dist le_rfl r
      have h' := label_le_dist le_rfl r.symm
      rw [dist_comm] at h'
      omega
    have b : f x = d+1 ∨ (g x ≤ g t + (d+1 - f x) ∧ g t ≤ g x + (d+1 - f x)) := by
      by_cases h : f x = d+1
      · exact .inl h
      obtain ⟨r,hr⟩ := layerGraph_dist_lt fr fn (show f x < f t by omega)
      rw [he,ht] at hr
      rw [he] at r
      have := label_le_dist le_rfl r
      have h' := label_le_dist le_rfl r.symm
      rw [dist_comm] at h'
      omega
    omega
  rcases ends with h | h
  · exact .inl fun x ↦ (aux x).1 h.1
  · exact .inr fun x ↦ (aux x).2 h.1

theorem class_iff (hd : 4 ≤ d) (hw : 64 ≤ w)
    (hi : 3 ≤ i) (hi' : i < d) (_hj : 3 ≤ j) (_hj' : j < d)
    (hg : realizes G d w i true) (hh : realizes H d w j true) :
    Nonempty (G ≃g H) ↔ i = j := by
  refine ⟨?_, fun h ↦ same_template hg (h.symm ▸ hh)⟩
  rintro ⟨e⟩
  obtain ⟨f, fr, fc, fa⟩ := hg
  obtain ⟨g, gr, gc, ga⟩ := hh
  have gn := occupied hw gc
  have gn' : ∀ k, 1 ≤ k → k ≤ d+1 → ∃ x, g (e x) = k := by
    intro k lo hi
    obtain ⟨y,hy⟩ := gn k lo hi
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,hy⟩
  have he : layerGraph f = layerGraph (fun x ↦ g (e x)) := by
    ext x y
    rw [layerGraph_adj, layerGraph_adj, ← fa, ← ga, e.map_rel_iff]
  have one : {x | f x = 1}.ncard = 1 := by
    rw [fc 1 le_rfl (by omega)]
    unfold sizes
    split_ifs <;> omega
  have last : {x | f x = d+1}.ncard = 1 := by
    rw [fc (d+1) (by omega) le_rfl]
    unfold sizes
    split_ifs <;> omega
  have counts (k l : ℕ) (hk : 1 ≤ k) (hk' : k ≤ d+1) (hl : 1 ≤ l) (hl' : l ≤ d+1)
      (h : ∀ x, f x = k ↔ g (e x) = l) : sizes w i k true = sizes w j l true := by
    rw [← fc k hk hk', ← gc l hl hl']
    apply Set.ncard_congr (fun x _ ↦ e x) (fun x hx ↦ (h x).mp hx)
      (fun _ _ _ _ h ↦ e.injective h)
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x, (h x).mpr hy,rfl⟩
  have hbig : 16 ≤ u w ∧ u w < v w+2 ∧ v w+2 < Y w+1 := by
    unfold u v X Y
    omega
  have center (k : ℕ) (a : 1 ≤ k) (b : k ≤ d+1)
      (h : ∀ x, f x = i ↔ g (e x) = k) : k = j := by
    have z := counts i k (by omega) (by omega) a b h
    simp only [sizes, if_true] at z
    split_ifs at z <;> omega
  rcases label_rigidity hd fr (g := fun x ↦ g (e x)) (fun x ↦ gr (e x))
    (occupied hw fc) gn' one last he with h|h
  · exact center i (by omega) (by omega) (fun x ↦ by have := h x; omega)
  · have cj := center (d+2-i) (by omega) (by omega) (fun x ↦ by have := h x; omega)
    have bad := counts (i-1) (j+1) (by omega) (by omega) (by omega) (by omega)
      (fun x ↦ by have := h x; omega)
    simp only [sizes, if_true] at bad
    split_ifs at bad <;> omega
end P285
