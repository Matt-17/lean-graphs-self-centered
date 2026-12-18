module

public import Mathlib
public import Wowii84.Main

public section

/-!
# Induced trees in graphs that are not self-centered

For a finite connected graph `G`, Erdős, Saks and Sós (1986) proved
`tree(G) ≥ 2 rad(G) - 1`, where `tree(G)` is the order of a largest induced tree.
Gebendorfer (2026) proved `tree(G) ≥ 2 rad(G)` when `G` has a cut vertex.

We prove `tree(G) ≥ 2 rad(G)` for every connected graph that is not self-centered
(`rad(G) ≠ diam(G)`). Graphs with a cut vertex are never self-centered, so this extends
Gebendorfer's theorem, and it shows that `tree(G) = 2 rad(G) - 1` forces `G` to be
self-centered.

The two cited theorems are taken from the Lean formalization by ProblemHunter
(github.com/ProblemHunter/wowii84-lean):
`two_mul_radius_le_largestInducedTreeSize_of_cut_vertex` (Gebendorfer) and
`chung_induced_tree_bound` (Erdős–Saks–Sós), together with its definition
`SimpleGraph.largestInducedTreeSize`. The new part is the lemma `core` and the
induction in `two_mul_radius_le_of_radius_ne_ediam`.

Proof idea. Take a smallest counterexample `G` with radius `r`. By Gebendorfer it has no
cut vertex. Deleting a vertex `x` gives a connected graph `G - x`. Its radius is at least
`r - 1`. Radius `≥ r + 1` is impossible by Erdős–Saks–Sós, and radius `r` with
`G - x` not self-centered is impossible by minimality. So every `x` is of one of two types:

* type D: some `y ≠ x` has all vertices other than `x` within distance `r - 1`;
* type S: all pairs of vertices other than `x` are within distance `r`.

`core` shows that these two types cannot cover all vertices of a graph that has two
vertices at distance `r + 1`.
-/

namespace SelfCentered

open SimpleGraph WrittenOnTheWallII.GraphConjecture84

/-- **Core lemma.** In a connected graph in which every vertex has eccentricity at least
`r ≥ 1` and some two vertices are at distance at least `r + 1`, some vertex `x` is of
neither type: no `y ≠ x` is within `r - 1` of all vertices except `x`, and some two
vertices other than `x` are more than `r` apart. -/
theorem core {α : Type*} {G : SimpleGraph α} (hG : G.Connected) (r : ℕ) (hr : 1 ≤ r)
    (hecc : ∀ u, ∃ w, r ≤ G.dist u w) (v a : α) (hva : r + 1 ≤ G.dist v a)
    (htype : ∀ x, (∃ y, y ≠ x ∧ ∀ u, u ≠ x → G.dist y u ≤ r - 1) ∨
      (∀ u w, u ≠ x → w ≠ x → G.dist u w ≤ r)) : False := by
  have hne : v ≠ a := by
    rintro rfl
    simp at hva
  -- `q` is any neighbour of `v`; it is still at distance `≥ r` from `a`.
  obtain ⟨q, hvq⟩ : ∃ q, G.Adj v q := by
    obtain ⟨p⟩ := hG v a
    exact ⟨p.snd, p.adj_snd (p.not_nil_of_ne hne)⟩
  have hqa : r ≤ G.dist q a := by
    have htri := hG.dist_triangle (u := v) (v := q) (w := a)
    rw [dist_eq_one_iff_adj.mpr hvq] at htri
    omega
  have hvq' : v ≠ q := hvq.ne
  have haq : a ≠ q := by
    intro h
    rw [← h, dist_self] at hqa
    omega
  rcases htype q with ⟨y, -, hy⟩ | hS
  · -- `q` has type D with witness `y`.
    rcases htype y with ⟨x', -, hx'⟩ | hSy
    · -- `y` has type D with witness `x'`; then `x' = q` and `a = y`.
      obtain ⟨w, hw⟩ := hecc x'
      have hwy : w = y := by
        by_contra h
        have := hx' w h
        omega
      rw [hwy] at hw
      have hx'q : x' = q := by
        by_contra h
        have h1 := hy x' h
        rw [G.dist_comm] at h1
        omega
      rw [hx'q] at hx'
      have hay : a = y := by
        by_contra h
        have := hx' a h
        omega
      have h2 := hy v hvq'
      rw [← hay, G.dist_comm] at h2
      omega
    · -- `y` cannot have type S: it would have to be `v` or `a`.
      by_cases hyv : y = v
      · have := hy a haq
        rw [hyv] at this
        omega
      by_cases hya : y = a
      · have := hy v hvq'
        rw [hya, G.dist_comm] at this
        omega
      have := hSy v a (Ne.symm hyv) (Ne.symm hya)
      omega
  · -- `q` cannot have type S, since `v` and `a` avoid `q`.
    have := hS v a hvq' haq
    omega

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Distances in a connected induced subgraph are at least the distances in `G`. -/
lemma dist_le_dist_induce {G : SimpleGraph α} {S : Set α} (hS : (G.induce S).Connected)
    (u w : S) : G.dist u w ≤ (G.induce S).dist u w := by
  obtain ⟨p, hp⟩ := hS.exists_walk_length_eq_dist u w
  have hm := G.dist_le (p.map (SimpleGraph.Embedding.induce S).toHom)
  rw [Walk.length_map] at hm
  exact hm.trans_eq hp

/-- **Main theorem.** A finite connected graph that is not self-centered
(`rad(G) ≠ diam(G)`) has an induced tree on at least `2 rad(G)` vertices. -/
theorem two_mul_radius_le_of_radius_ne_ediam {G : SimpleGraph α} (hG : G.Connected)
    (hns : G.radius ≠ G.ediam) : 2 * G.radius.toNat ≤ largestInducedTreeSize G := by
  classical
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    have : Nonempty α := hG.nonempty
    by_cases hcut : ∃ x, ¬ (G.induce ({x}ᶜ : Set α)).Connected
    · exact two_mul_radius_le_largestInducedTreeSize_of_cut_vertex hG hcut
    push Not at hcut
    by_contra hbound
    set r := G.radius.toNat with hrdef
    have hr : 1 ≤ r := by omega
    have hGfin : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
    have hrcast : (r : ℕ∞) = G.radius := ENat.natCast_toNat hGfin
    -- Every vertex has eccentricity at least `r`.
    have hecc : ∀ u, ∃ w, r ≤ G.dist u w := by
      intro u
      obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite u
      refine ⟨w, ENat.toNat_le_of_le_natCast ?_⟩
      rw [(hG u w).coe_dist_eq_edist, hw]
      exact G.radius_le_eccent
    -- Two vertices at distance at least `r + 1`.
    obtain ⟨v, a, hva⟩ := G.exists_edist_eq_ediam_of_finite
    have hlt : G.radius < G.ediam :=
      lt_of_le_of_ne ((G.radius_le_eccent (u := v)).trans G.eccent_le_ediam) hns
    have hva' : r + 1 ≤ G.dist v a := by
      have h1 : (r : ℕ∞) < G.dist v a := by
        rw [hrcast, (hG v a).coe_dist_eq_edist, hva]
        exact hlt
      have := ENat.natCast_lt_natCast.mp h1
      omega
    -- Every vertex has type D or type S.
    have htype : ∀ x, (∃ y, y ≠ x ∧ ∀ u, u ≠ x → G.dist y u ≤ r - 1) ∨
        (∀ u w, u ≠ x → w ≠ x → G.dist u w ≤ r) := by
      intro x
      have hHtree := largestInducedTreeSize_induce_le G ({x}ᶜ : Set α)
      set H := G.induce ({x}ᶜ : Set α)
      have hH : H.Connected := hcut x
      have : Nonempty ↥({x}ᶜ : Set α) := hH.nonempty
      by_cases hdrop : H.radius.toNat ≤ r - 1
      · obtain ⟨c, hcx, -, -, hc⟩ := radius_drop_witness hG x hH hr hdrop
        exact Or.inl ⟨c, hcx, hc⟩
      right
      by_cases hHns : H.radius = H.ediam
      · -- `H` is self-centered; its radius is at most `r` by Erdős–Saks–Sós.
        have hchung := chung_induced_tree_bound (G := H) hH
        have hrH : H.radius.toNat ≤ r := by omega
        have hHfin : H.ediam ≠ ⊤ := hHns ▸ H.radius_ne_top_iff.mpr hH
        intro u w hu hw
        let u' : ↥({x}ᶜ : Set α) := ⟨u, by simpa using hu⟩
        let w' : ↥({x}ᶜ : Set α) := ⟨w, by simpa using hw⟩
        have h1 := dist_le_dist_induce hH u' w'
        have h2 : H.dist u' w' ≤ H.ediam.toNat := H.dist_le_diam hHfin
        rw [← hHns] at h2
        exact h1.trans (h2.trans hrH)
      · -- `H` is a smaller graph that is not self-centered.
        have hcard : Fintype.card ↥({x}ᶜ : Set α) < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := x) (by simp)
        have hIH := ih _ hcard hH hHns rfl
        omega
    exact core hG r hr hecc v a hva' htype

/-- Equality in the Erdős–Saks–Sós bound `tree(G) ≥ 2 rad(G) - 1` forces `G` to be
self-centered. -/
theorem radius_eq_ediam_of_largestInducedTreeSize_lt {G : SimpleGraph α} (hG : G.Connected)
    (h : largestInducedTreeSize G < 2 * G.radius.toNat) : G.radius = G.ediam := by
  by_contra hns
  have := two_mul_radius_le_of_radius_ne_ediam hG hns
  omega

end SelfCentered

#print axioms SelfCentered.two_mul_radius_le_of_radius_ne_ediam
#print axioms SelfCentered.radius_eq_ediam_of_largestInducedTreeSize_lt
