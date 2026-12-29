import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Bipartite

open SimpleGraph
namespace P285
variable {V : Type} [Finite V]

def trees (G : SimpleGraph V) : Set (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree}

noncomputable def tau (G : SimpleGraph V) : ℕ := (trees G).ncard

def admissible (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.Connected ∧ G.IsBipartite ∧ G.diam = d

theorem tau_mono {G H : SimpleGraph V} (h : G ≤ H) : tau G ≤ tau H :=
  Set.ncard_le_ncard (s := trees G) (t := trees H) fun _ ht ↦ ⟨le_trans ht.1 h, ht.2⟩

theorem tau_strict {G H : SimpleGraph V} (h : G < H) (hc : H.Connected) :
    tau G < tau H := by
  apply Set.ncard_lt_ncard (s := trees G) (t := trees H)
  refine ⟨fun _ ht ↦ ⟨le_trans ht.1 h.le, ht.2⟩, fun hsub ↦ h.not_ge ?_⟩
  intro x y hxy
  have hn : ¬(⊥ : SimpleGraph V).Reachable x y := mt reachable_bot.mp hxy.ne
  have ha : (edge x y).IsAcyclic := by
    simpa using IsAcyclic.sup_edge_of_not_reachable hn isAcyclic_bot
  obtain ⟨T, he, ht, htree⟩ := hc.exists_isTree_le_of_le_of_isAcyclic
    ((edge_le_iff H).mpr (.inr hxy)) ha
  have hle : T ≤ G := (hsub (show T ∈ trees H from ⟨ht, htree⟩)).1
  exact ((edge_le_iff G).mp (he.trans hle)).resolve_left hxy.ne

def X (w : ℕ) := (w+1)/2
def Y (w : ℕ) := w/2
def u (w : ℕ) := X w/2
def v (w : ℕ) := (X w+1)/2
def D (w : ℕ) := (Y w+1)*(Y w+2)^X w*(X w+2)^Y w
def first (w : ℕ) := (u w+1)*(v w+1)*D w
def second (w : ℕ) := u w*(v w+2)*D w

def sizes (w i j : ℕ) (runner : Bool) : ℕ :=
  if j+1 = i then (if runner then u w else u w+1)
  else if j = i then Y w+1
  else if j = i+1 then (if runner then v w+2 else v w+1)
  else 1

/-- One-based layer labels. No choice of root is part of a graph. -/
def realizes (G : SimpleGraph V) (d w i : ℕ) (runner : Bool) : Prop :=
  ∃ f : V → ℕ, (∀ x, 1 ≤ f x ∧ f x ≤ d+1) ∧
    (∀ j, 1 ≤ j → j ≤ d+1 → {x | f x = j}.ncard = sizes w i j runner) ∧
    (∀ x y, G.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x)

abbrev Graph (d w : ℕ) := SimpleGraph (Fin (d+1+w))
def patternAt (d w : ℕ) (G : Graph d w) (b : Bool) :=
  ∃ i, 3 ≤ i ∧ i < d ∧ realizes G d w i b

/-- The unrestricted target, kept separate from the lemmas proved here. -/
def Goal285 : Prop :=
  ∀ d w : ℕ, 4 ≤ d → 64 ≤ w →
    second w < first w ∧
    (∀ b : Bool, ∀ i, 3 ≤ i → i < d →
      ∃ G : Graph d w, admissible G d ∧ realizes G d w i b) ∧
    (∀ G : Graph d w, admissible G d →
      tau G ≤ first w ∧ (tau G = first w ↔ patternAt d w G false) ∧
      (tau G < first w → tau G ≤ second w) ∧
      (tau G = second w ↔ patternAt d w G true)) ∧
    (∀ (G H : Graph d w) (i j : ℕ), 3 ≤ i → i < d → 3 ≤ j → j < d →
      realizes G d w i true → realizes H d w j true → (Nonempty (G ≃g H) ↔ i = j))

end P285
