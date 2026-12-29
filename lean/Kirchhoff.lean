import Count
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Matrix Finset SimpleGraph
open scoped Classical
namespace P285
noncomputable section
section CB

variable {N E R : Type} [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E]
  [CommRing R]

omit [DecidableEq E] in
/-- Rectangular determinant expansion, prior to grouping by the chosen columns. -/
theorem det_mul_rect (A : Matrix N E R) (B : Matrix E N R) :
    (A * B).det =
      ∑ p : N → E, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
    sum_mul, prod_mul_distrib, submatrix_apply, id_eq, mul_assoc]
  rw [sum_comm]

omit [Fintype E] [DecidableEq E] in
theorem inj_minor {A : Matrix N E R} {p : N → E}
    (h : (A.submatrix id p).det ≠ 0) : Function.Injective p := by
  intro i j hij
  by_contra hne
  exact h (det_zero_of_column_eq hne fun k => by simp [hij])

/-- A fiber contributing the Cauchy–Binet product for one set of columns. -/
theorem fiber_minor (A : Matrix N E R) (B : Matrix E N R)
    (q : N → E) (hq : Function.Injective q) :
    (∑ p : N → E with univ.image p = univ.image q,
      (A.submatrix id p).det * ∏ i, B (p i) i) =
    (A.submatrix id q).det * (B.submatrix q id).det := by
  rw [← det_mul, det_mul_rect]
  have sub (p : N → E) (hp : (A.submatrix id p).det ≠ 0)
      (hpq : ∀ i, ∃ j, q j = p i) : univ.image p = univ.image q := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      obtain ⟨j, hj⟩ := hpq i
      exact mem_image.mpr ⟨j, mem_univ _, hj⟩
    · rw [card_image_of_injective _ hq, card_image_of_injective _ (inj_minor hp)]
  calc
    _ = ∑ p : N → E with ∀ i, ∃ j, q j = p i,
        (A.submatrix id p).det * ∏ i, B (p i) i := by
      refine sum_subset ?_ ?_
      · intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨hp.1, fun i => ?_⟩
        have hm : p i ∈ univ.image q := hp.2 ▸ mem_image_of_mem p (mem_univ i)
        simpa using hm
      · intro p hp hn
        have h0 : (A.submatrix id p).det = 0 := by
          by_contra hne
          exact hn (mem_filter.mpr ⟨mem_univ _, sub p hne (mem_filter.mp hp).2⟩)
        rw [h0, zero_mul]
    _ = _ := by
      symm
      refine sum_bij (fun f _ => q ∘ f) ?_ ?_ ?_ ?_
      · exact fun f _ => mem_filter.mpr ⟨mem_univ _, fun i => ⟨f i, rfl⟩⟩
      · exact fun f _ g _ h => funext fun i => hq (congrFun h i)
      · intro p hp
        choose f hf using (mem_filter.mp hp).2
        exact ⟨f, mem_univ _, funext hf⟩
      · intro f hf
        rfl

/-- Weighted Gram determinant over a prescribed family of unit minors.
The first hypothesis excludes every other nonzero minor. -/
theorem gram_unit_minors {J : Type} (A : Matrix N E R) (w : E → R)
    (s : Finset J) (C : J → Finset E) (hinj : Function.Injective C)
    (honly : ∀ p : N → E, (A.submatrix id p).det ≠ 0 → univ.image p ∈ s.image C)
    (hunit : ∀ j ∈ s, ∃ q : N → E, Function.Injective q ∧
      univ.image q = C j ∧ (A.submatrix id q).det ^ 2 = 1) :
    (A * (of fun e i => w e * A i e)).det = ∑ j ∈ s, ∏ e ∈ C j, w e := by
  let B : Matrix E N R := of fun e i => w e * A i e
  let f : (N → E) → R := fun p => (A.submatrix id p).det * ∏ i, B (p i) i
  let t := univ.filter (fun p : N → E => univ.image p ∈ s.image C)
  have ht : ∀ p ∈ t, univ.image p ∈ s.image C := fun _ hp => (mem_filter.mp hp).2
  calc
    _ = ∑ p ∈ t, f p := by
      rw [det_mul_rect]
      symm
      exact sum_filter_of_ne fun p _ hp => honly p (left_ne_zero_of_mul hp)
    _ = ∑ j ∈ s, ∑ p ∈ t with univ.image p = C j, f p := by
      rw [← sum_fiberwise_of_maps_to (g := fun p => univ.image p) ht,
        sum_image hinj.injOn]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨q, hq, hi, hu⟩ := hunit j hj
      have htj : t.filter (fun p => univ.image p = C j) =
          univ.filter (fun p => univ.image p = C j) := by
        ext p
        simp only [t, mem_filter, mem_univ, true_and]
        exact and_iff_right_of_imp fun h => h.symm ▸ mem_image_of_mem C hj
      rw [htj, ← hi]
      unfold f
      rw [fiber_minor A B q hq, prod_image hq.injOn]
      have hb : (B.submatrix q id).det =
          (∏ i, w (q i)) * (A.submatrix id q).det := by
        conv_rhs => rhs; rw [← det_transpose]
        exact det_mul_column (fun i => w (q i)) (A.submatrix id q)ᵀ
      rw [hb, mul_left_comm, ← pow_two, hu, mul_one]

end CB

variable {V : Type} [DecidableEq V]
abbrev Away (r : V) := {v : V // v ≠ r}

omit [DecidableEq V] in
private theorem ends_exist (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e :=
  Sym2.ind (fun x y => ⟨(x,y), rfl⟩) e

def ends (e : Sym2 V) : V × V := (ends_exist e).choose

omit [DecidableEq V] in
theorem ends_spec (e : Sym2 V) : s((ends e).1, (ends e).2) = e :=
  (ends_exist e).choose_spec

def deltaAway (r x : V) : Away r → ℤ := fun i => if i.val = x then 1 else 0

@[simp] theorem deltaAway_root (r : V) : deltaAway r r = 0 := by
  funext i
  exact if_neg i.property

/-- A fixed choice of orientation; nonedges have zero columns. -/
def signedInc (G : SimpleGraph V) (r : V) : Matrix (Away r) (Sym2 V) ℤ :=
  of fun i e => if e ∈ G.edgeSet then
    deltaAway r (ends e).1 i - deltaAway r (ends e).2 i else 0

theorem signedInc_col {G : SimpleGraph V} {x y : V} (r : V) (h : G.Adj x y) :
    (signedInc G r).col s(x,y) = deltaAway r x - deltaAway r y ∨
    (signedInc G r).col s(x,y) = deltaAway r y - deltaAway r x := by
  rcases Sym2.eq_iff.mp (ends_spec s(x,y)) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    ext i
    simp [signedInc, hx, hy, h]
  · right
    ext i
    simp [signedInc, hx, hy, h]

variable [Fintype V] {G T : SimpleGraph V} {r : V} {q : Away r → Sym2 V}

theorem minor_unit (hT : T.Connected) (htg : T ≤ G)
    (hq : univ.image q = treeEdges T) :
    ((signedInc G r).submatrix id q).det ^ 2 = 1 := by
  let A := (signedInc G r).submatrix id q
  have step (x y : V) (h : T.Adj x y) :
      ∃ v, A *ᵥ v = deltaAway r y - deltaAway r x := by
    have hm : s(x,y) ∈ univ.image q := hq.symm ▸ mem_treeEdges.mpr h
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    have hcol : A.col i = (signedInc G r).col s(x,y) := by
      rw [← hi]; rfl
    rcases signedInc_col r (htg h) with h1 | h1
    · exact ⟨-Pi.single i 1, by rw [mulVec_neg, mulVec_single_one, hcol, h1, neg_sub]⟩
    · exact ⟨Pi.single i 1, by rw [mulVec_single_one, hcol, h1]⟩
  have span (x : V) : ∃ v, A *ᵥ v = deltaAway r x := by
    have h := (reachable_iff_reflTransGen r x).mp (hT r x)
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail h hxy ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := step _ _ hxy
      exact ⟨b + a, by rw [mulVec_add, hb, ha, sub_add_cancel]⟩
  choose v hv using span
  let B : Matrix (Away r) (Away r) ℤ := of fun i j => v j.val i
  have hr : A * B = 1 := by
    ext i j
    change (A *ᵥ v j.val) i = _
    rw [hv, one_apply]
    simp [deltaAway, Subtype.val_inj]
  have hd : A.det * B.det = 1 := by rw [← det_mul, hr, det_one]
  have hu : IsUnit A.det := ⟨⟨_, _, hd, (mul_comm _ _).trans hd⟩, rfl⟩
  change A.det ^ 2 = 1
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]


theorem minor_connected (hq : univ.image q = treeEdges T)
    (hn : ((signedInc G r).submatrix id q).det ≠ 0) : T.Connected := by
  let A := (signedInc G r).submatrix id q
  let f : V → ℤ := fun x => if T.Reachable r x then 0 else 1
  let v : Away r → ℤ := fun i => f i.val
  have ev (x : V) : deltaAway r x ⬝ᵥ v = f x := by
    by_cases h : x = r
    · subst x
      simp [f]
    · let j : Away r := ⟨x, h⟩
      have hj : deltaAway r x = Pi.single j 1 := by
        ext i
        simp [deltaAway, Pi.single_apply, j, Subtype.ext_iff]
      rw [hj, single_dotProduct, one_mul]
  have hz : Aᵀ *ᵥ v = 0 := by
    funext i
    change (signedInc G r).col (q i) ⬝ᵥ v = 0
    have hx : q i ∈ treeEdges T := hq ▸ mem_image_of_mem q (mem_univ i)
    let x := (ends (q i)).1
    let y := (ends (q i)).2
    have he : s(x,y) = q i := ends_spec _
    have ha : T.Adj x y := (T.mem_edgeSet).mp (he.symm ▸ mem_treeEdges.mp hx)
    have hf : f x = f y := by
      have hiff : T.Reachable r x ↔ T.Reachable r y :=
        ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
      simp [f, hiff]
    by_cases hg : q i ∈ G.edgeSet
    · have hcol : (signedInc G r).col (q i) = deltaAway r x - deltaAway r y := by
        ext k
        simp [signedInc, hg, x, y]
      rw [hcol, sub_dotProduct, ev, ev, hf, sub_self]
    · have hcol : (signedInc G r).col (q i) = 0 := by
        ext k
        simp [signedInc, hg]
      rw [hcol, zero_dotProduct]
  have hc (x : V) : T.Reachable r x := by
    by_contra hx
    have hxr : x ≠ r := by rintro rfl; exact hx .rfl
    have hi : v ⟨x,hxr⟩ = 1 := if_neg hx
    have hd := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz
      (i := ⟨x,hxr⟩) (by rw [hi]; exact one_mem _)
    rw [det_transpose] at hd
    exact hn hd
  have : Nonempty V := ⟨r⟩
  exact .mk (fun x y => (hc x).symm.trans (hc y))

theorem away_card (r : V) : Fintype.card (Away r) + 1 = Fintype.card V := by
  have : Nonempty V := ⟨r⟩
  have hp := Fintype.card_pos (α := V)
  change Fintype.card {x : V // ¬ x = r} + 1 = _
  rw [Fintype.card_subtype_compl]
  simp
  omega

omit [DecidableEq V] in
theorem treeEdges_card (T : SimpleGraph V) :
    Nat.card T.edgeSet = (treeEdges T).card := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
  rfl

theorem minor_only_tree (hn : ((signedInc G r).submatrix id q).det ≠ 0) :
    univ.image q ∈ (treeFinset G).image treeEdges := by
  let S := univ.image q
  let T := fromEdgeSet (S : Set (Sym2 V))
  have hs : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    by_contra hx
    exact hn (det_eq_zero_of_column_eq_zero i (by intro k; simp [signedInc, hx]))
  have ht : T.edgeSet = S := by
    unfold T
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm Set.sdiff_subset fun e he =>
      ⟨he, G.edgeSet_subset_compl_diagSet (hs he)⟩
  have he : univ.image q = treeEdges T := by
    ext e
    rw [mem_treeEdges, ht]
    rfl
  refine mem_image.mpr ⟨T, mem_treeFinset.mpr ⟨edgeSet_subset_edgeSet.mp (ht.symm ▸ hs),
    isTree_iff_connected_and_card.mpr ⟨minor_connected he hn, ?_⟩⟩, he.symm⟩
  rw [treeEdges_card, ← he, card_image_of_injective _ (inj_minor hn), card_univ,
    away_card, Nat.card_eq_fintype_card]

theorem tree_minor_exists (r : V) (ht : T.IsTree) (htg : T ≤ G) :
    ∃ q : Away r → Sym2 V, Function.Injective q ∧
      univ.image q = treeEdges T ∧ ((signedInc G r).submatrix id q).det ^ 2 = 1 := by
  have hc := (isTree_iff_connected_and_card.mp ht).2
  rw [treeEdges_card, Nat.card_eq_fintype_card] at hc
  let e : Away r ≃ ↥(treeEdges T) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]
    exact Nat.add_right_cancel ((away_card r).trans hc.symm))
  let p : Away r → Sym2 V := fun i => (e i).val
  have he : univ.image p = treeEdges T := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      exact mem_image.mpr ⟨i, mem_univ i, congrArg Subtype.val hi⟩
  exact ⟨p, Subtype.val_injective.comp e.injective, he, minor_unit ht.connected htg he⟩

variable {R : Type} [CommRing R]

def incidenceR (R : Type) [CommRing R] (G : SimpleGraph V) (r : V) :
    Matrix (Away r) (Sym2 V) R := (signedInc G r).map (Int.castRingHom R)

theorem gram_tree (G : SimpleGraph V) (r : V) (w : Sym2 V → R) :
    (incidenceR R G r * of (fun e i => w e * incidenceR R G r i e)).det =
      weightedTrees G w := by
  have hi : Function.Injective (treeEdges (V := V)) := by
    intro S T he
    apply edgeSet_injective
    ext e
    rw [← mem_treeEdges, ← mem_treeEdges, he]
  have hd (p : Away r → Sym2 V) :
      ((incidenceR R G r).submatrix id p).det =
      (Int.castRingHom R) ((signedInc G r).submatrix id p).det :=
    ((Int.castRingHom R).map_det ((signedInc G r).submatrix id p)).symm
  refine gram_unit_minors _ w (treeFinset G) treeEdges hi ?_ ?_
  · intro p hp
    apply minor_only_tree (q := p) (G := G)
    intro h0
    exact hp (by rw [hd, h0, map_zero])
  · intro T ht
    obtain ⟨htg, ht⟩ := mem_treeFinset.mp ht
    obtain ⟨p, hp, he, hu⟩ := tree_minor_exists r ht htg
    exact ⟨p, hp, he, by rw [hd, ← map_pow, hu, map_one]⟩


omit [Fintype V] in
theorem signedInc_zero (i : Away r) {e : Sym2 V} (h : e ∉ G.incidenceSet i.val) :
    signedInc G r i e = 0 := by
  by_cases he : e ∈ G.edgeSet
  · have hn : i.val ∉ e := fun hx => h ⟨he, hx⟩
    rw [← ends_spec e, Sym2.mem_iff, not_or] at hn
    simp [signedInc, deltaAway, he, hn.1, hn.2]
  · simp [signedInc, he]

omit [Fintype V] in
theorem signedInc_square (i : Away r) {e : Sym2 V} (h : e ∈ G.incidenceSet i.val) :
    signedInc G r i e * signedInc G r i e = 1 := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h.2
  have ha := (G.mem_incidenceSet _ _).mp h
  rcases signedInc_col r ha with h1 | h1 <;>
    have hi := congrFun h1 i <;>
    simp only [col_apply, Pi.sub_apply] at hi <;>
    simp [hi, deltaAway, ha.ne]

omit [Fintype V] in
theorem signedInc_cross (i j : Away r) (h : G.Adj i.val j.val) :
    signedInc G r i s(i.val,j.val) * signedInc G r j s(i.val,j.val) = -1 := by
  rcases signedInc_col r h with h1 | h1 <;>
    have hi := congrFun h1 i <;> have hj := congrFun h1 j <;>
    simp only [col_apply, Pi.sub_apply] at hi hj <;>
    simp [hi, hj, deltaAway, h.ne, h.ne.symm]

/-- Weighted graph Laplacian with the diagonal written as a sum over vertices. -/
def weightedLap (G : SimpleGraph V) (w : Sym2 V → R) : Matrix V V R :=
  of fun x y => if x = y then ∑ z : V, if G.Adj x z then w s(x,z) else 0
    else if G.Adj x y then -w s(x,y) else 0

theorem weightedDegree_incidence (G : SimpleGraph V) (w : Sym2 V → R) (x : V) :
    (∑ z : V, if G.Adj x z then w s(x,z) else 0) =
      ∑ e : Sym2 V with e ∈ G.incidenceSet x, w e := by
  rw [← sum_filter]
  refine sum_bij (fun z _ => s(x,z)) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (G.mem_incidenceSet x z).mpr (mem_filter.mp hz).2⟩
  · intro z _ t _ h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro e he
    have h := (mem_filter.mp he).2
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h.2
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, (G.mem_incidenceSet x y).mp h⟩, rfl⟩
  · exact fun _ _ => rfl

theorem weightedLap_gram (G : SimpleGraph V) (r : V) (w : Sym2 V → R) :
    (weightedLap G w).submatrix (fun i : Away r => i.val) (fun i : Away r => i.val) =
      incidenceR R G r * of (fun e i => w e * incidenceR R G r i e) := by
  ext i j
  rw [submatrix_apply, weightedLap, of_apply, mul_apply]
  by_cases h : i.val = j.val
  · obtain rfl := Subtype.ext h
    rw [if_pos rfl, weightedDegree_incidence, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rw [of_apply, mul_left_comm]
    by_cases he : e ∈ G.incidenceSet i.val
    · rw [if_pos he]
      have h1 := congrArg (Int.castRingHom R) (signedInc_square i he)
      rw [map_mul, map_one] at h1
      exact (congrArg (w e * ·) h1 |>.trans (mul_one _)).symm
    · simp [incidenceR, signedInc_zero i he, he]
  · rw [if_neg h]
    rw [sum_eq_single s(i.val,j.val)]
    · rw [of_apply, mul_left_comm]
      by_cases ha : G.Adj i.val j.val
      · rw [if_pos ha]
        have h1 := congrArg (Int.castRingHom R) (signedInc_cross i j ha)
        rw [map_mul, map_neg, map_one] at h1
        exact (congrArg (w s(i.val,j.val) * ·) h1 |>.trans (mul_neg_one _)).symm
      · have he : s(i.val,j.val) ∉ G.incidenceSet i.val :=
          mt (G.mem_incidenceSet _ _).mp ha
        simp [ha, incidenceR, signedInc_zero i he]
    · intro e _ he
      by_cases hi : e ∈ G.incidenceSet i.val
      · have hj : e ∉ G.incidenceSet j.val := fun hj =>
          he ((Sym2.mem_and_mem_iff h).mp ⟨hi.2, hj.2⟩)
        simp [incidenceR, signedInc_zero j hj]
      · simp [incidenceR, signedInc_zero i hi]
    · simp

theorem weighted_matrix_tree (G : SimpleGraph V) (r : V) (w : Sym2 V → R) :
    ((weightedLap G w).submatrix (fun i : Away r => i.val) (fun i : Away r => i.val)).det =
      weightedTrees G w := by
  rw [weightedLap_gram, gram_tree]

theorem weighted_matrix_tree_one (G : SimpleGraph V) (r : V) :
    ((weightedLap G (fun _ => (1 : R))).submatrix
      (fun i : Away r => i.val) (fun i : Away r => i.val)).det = (tau G : R) := by
  rw [weighted_matrix_tree, weightedTrees_one]

theorem weighted_matrix_tree_single (G : SimpleGraph V) (r : V) (e : Sym2 V) (x : R) :
    ((weightedLap G (fun f => if f = e then x else 1)).submatrix
      (fun i : Away r => i.val) (fun i : Away r => i.val)).det =
        (tau (G.deleteEdges {e}) : R) + (edgeLoss G e : R) * x := by
  rw [weighted_matrix_tree]
  refine Eq.trans ?_ (weightedTrees_single G e x)
  apply congrArg (weightedTrees G)
  funext f
  by_cases h : f = e <;> simp [h]

theorem weighted_matrix_tree_orbit (G : SimpleGraph V) (r : V) (C : Finset (Sym2 V))
    (e : Sym2 V) (h : ∀ f ∈ C, ∃ φ : G ≃g G, e.map φ = f) (z : R) (hz : z * z = 0) :
    ((weightedLap G (fun f => if f ∈ C then 1 + z else 1)).submatrix
      (fun i : Away r => i.val) (fun i : Away r => i.val)).det =
        (tau G : R) + ((C.card * (tau G - tau (G.deleteEdges {e})) : ℕ) : R) * z := by
  rw [weighted_matrix_tree]
  refine Eq.trans ?_ (weightedTrees_orbit_firstOrder G C e h z hz)
  apply congrArg (weightedTrees G)
  funext f
  by_cases hf : f ∈ C <;> simp [hf]

end
end P285
#print axioms P285.det_mul_rect
#print axioms P285.fiber_minor
#print axioms P285.gram_unit_minors
#print axioms P285.minor_unit
#print axioms P285.minor_connected
#print axioms P285.minor_only_tree
#print axioms P285.tree_minor_exists
#print axioms P285.gram_tree
#print axioms P285.weightedLap_gram
#print axioms P285.weighted_matrix_tree
#print axioms P285.weighted_matrix_tree_one
#print axioms P285.weighted_matrix_tree_single
#print axioms P285.weighted_matrix_tree_orbit
