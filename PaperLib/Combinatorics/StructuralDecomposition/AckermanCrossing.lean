module

public import PaperLib.Combinatorics.StructuralDecomposition.KPlanarDrawing
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.StructuralDecomposition.AckermanReduction
import PaperLib.Combinatorics.StructuralDecomposition.AckermanTriangleFreeCharge
import PaperLib.Combinatorics.StructuralDecomposition.AckermanTripleCharge

/-!
# Linear crossing inequalities and Ackerman's crossing lemma

We prove Ackerman's bound of $6(n-2)$ edges for a $4$-planar graph. We cut continuous
paths at their interior intersections and count face boundaries in a rotation system.
In particular, we need no transversality assumption or bound of one intersection per
pair of independent edges.

We isolate triples of pairwise intersecting edges. A separate Euler count pays for the
edges deleted in isolating them. This leaves a discharging argument on the part with
no such triples.

Ackerman's improved linear inequality and the cubic estimates below still depend on the
linear crossing inequality of Pach, Radoičić, Tardos and Tóth, stated as a megatheorem.

## References

* J. Pach, R. Radoičić, G. Tardos and G. Tóth,
  [Improving the Crossing Lemma by Finding More Crossings in Sparse Graphs](
  https://doi.org/10.1007/s00454-006-1264-9) (2006), Corollary 4.1.
* E. Ackerman, [On topological graphs with at most four crossings per edge](
  https://doi.org/10.1016/j.comgeo.2019.101574) (2019),
  [preprint](https://arxiv.org/abs/1509.01932), Theorems 4–6.
* A. Büngener, [A Simplified Proof for the Edge-Density of 4-Planar Graphs](
  https://arxiv.org/abs/2509.20999v3) (2026), Theorem 1.
* A. Dumitrescu, [The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)
  (2022), licensed under CC BY 4.0.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### Small graphs -/

section SmallGraphs

private lemma two_mul_ncard_edgeSet_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Nat.card V * (Nat.card V - 1) := by
  classical
  let _ := Fintype.ofFinite V
  rw [← coe_edgeFinset G, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    ← Nat.two_mul_choose_two]
  exact Nat.mul_le_mul_left 2 card_edgeFinset_le_card_choose_two

/-- The linear bound of Pach et al. for graphs on three to eight vertices.
In this range it follows from Euler's inequality and the bound $m ≤ n(n-1)/2$. -/
theorem pach_radoicic_tardos_toth_linear_of_card_le_eight {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV₃ : 3 ≤ Nat.card V) (hV₈ : Nat.card V ≤ 8) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) := by
  have heul := ncard_edgeSet_add_six_le_topologicalCrossingNumber G hV₃
  have hdeg := two_mul_ncard_edgeSet_le G
  interval_cases hcard : Nat.card V <;> omega

/-- The linear bound of Pach et al. for planar graphs on at least three vertices. -/
theorem pach_radoicic_tardos_toth_linear_of_isTopologicallyPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) := by
  have hcr0 := (isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero G).mp hplan
  have heul := ncard_edgeSet_add_six_le_topologicalCrossingNumber G hV
  omega

/-- Every graph on three to ten vertices satisfies Ackerman's edge bound, regardless of
whether it is 4-planar. -/
theorem ackerman_fourPlanar_bound_of_card_le_ten {V : Type*} [Finite V] (G : SimpleGraph V)
    (hV₃ : 3 ≤ Nat.card V) (hV₁₀ : Nat.card V ≤ 10) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V := by
  have hdeg := two_mul_ncard_edgeSet_le G
  interval_cases hcard : Nat.card V <;> omega

/-- The hypothesis `3 ≤ Nat.card V` in `pach_radoicic_tardos_toth_linear_crossing_le`
is necessary, as $K_2$ has one edge and crossing number zero. -/
theorem not_pach_radoicic_tardos_toth_linear_completeGraph_fin2 :
    ¬ (24 * (completeGraph (Fin 2)).edgeSet.ncard ≤
      6 * (completeGraph (Fin 2)).topologicalCrossingNumber + 103 * (Nat.card (Fin 2) - 2)) := by
  have hedge : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hcard : Nat.card (Fin 2) = 2 := by simp
  have hcr := (isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero _).mp
    (isTopologicallyPlanar_of_card_le_four (completeGraph (Fin 2)) (by simp))
  omega

/-- Ackerman's edge bound fails for $K_2$, which is even planar. -/
theorem not_ackerman_fourPlanar_bound_completeGraph_fin2 :
    (completeGraph (Fin 2)).IsKPlanar 4 ∧
      ¬ ((completeGraph (Fin 2)).edgeSet.ncard + 12 ≤ 6 * Nat.card (Fin 2)) := by
  have hedge : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hp := isTopologicallyPlanar_of_card_le_four (completeGraph (Fin 2)) (by simp)
  refine ⟨((isKPlanar_zero_iff_isTopologicallyPlanar _).mpr hp).mono_k (by decide), ?_⟩
  rw [hedge, show Nat.card (Fin 2) = 2 by simp]
  decide

/-- The density assumption in Ackerman's crossing lemma cannot be dropped. For $K_5$
the proposed lower bound is $40/29$, whereas the crossing number is one. -/
theorem not_ackerman_div_le_completeGraph_fin5 :
    0 < Nat.card (Fin 5) ∧
      ¬ ((1 / 29 : ℝ) * ((completeGraph (Fin 5)).edgeSet.ncard : ℝ) ^ 3 /
          (Nat.card (Fin 5) : ℝ) ^ 2 ≤
        ((completeGraph (Fin 5)).topologicalCrossingNumber : ℝ)) := by
  have hedge : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  refine ⟨by simp, ?_⟩
  rw [hedge, topologicalCrossingNumber_completeGraph_fin5, show Nat.card (Fin 5) = 5 by simp]
  norm_num

end SmallGraphs

/-! ### The linear bounds and the crossing lemma -/

/-- The linear crossing inequality of Pach, Radoičić, Tardos and Tóth (Corollary 4.1).
A graph on $n ≥ 3$ vertices with $m$ edges has crossing number at least
$4m - \frac{103}{6}(n-2)$. -/
megatheorem pach_radoicic_tardos_toth_linear_crossing_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2)

/-- Ackerman's edge bound. A 4-planar graph on $n ≥ 4$ vertices has at most $6(n-2)$ edges.

Theorem 4 of Ackerman's preprint assumes a simple topological drawing. Here we allow two
edges to meet more than once, as in the paragraph following that theorem. Each interior
intersection counts as a crossing, including tangencies. -/
theorem IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le
    {V : Type u} [Finite V] {G : SimpleGraph V} (h4 : G.IsKPlanar 4) (hV : 4 ≤ Nat.card V) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V := by
  classical
  by_contra! hbad
  obtain ⟨D, ι, _, _, Q, T, n, he, ht, ho, hm⟩ :=
    h4.exists_heavy_triangleFreeOutside (by omega) hbad
  let := Fintype.ofFinite D
  obtain ⟨w, hw, hs⟩ := ht.exists_charge
  have hc := ho.charge_bound hw
  unfold Planarization.HasEulerBound at he
  have hpart := Q.card_darts ho.crossing
  omega

/-- Ackerman's linear bound $\operatorname{cr}(G) ≥ 5m - \frac{139}{6}(n-2)$ for a graph
with $n ≥ 4$ vertices and $m$ edges, with denominators cleared. -/
@[megatheorem_corollary]
theorem ackerman_linear_topologicalCrossingNumber_le_of_four_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 4 ≤ Nat.card V) :
    30 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) := by
  obtain ⟨H, -, hH4, hHcard, hHcr⟩ := exists_le_isKPlanar_topologicalCrossingNumber G 4
  have hHedge := IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le hH4 hV
  have hHprtt := pach_radoicic_tardos_toth_linear_crossing_le H (by omega)
  omega

/-- The slightly weaker bound $\operatorname{cr}(G) ≥ 5m - \frac{139}{6}n$, valid for every
finite graph. This is the form we use for vertex sampling. -/
@[megatheorem_corollary]
theorem ackerman_linear_topologicalCrossingNumber_ge
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    5 * (G.edgeSet.ncard : ℝ) - (139 / 6 : ℝ) * (Nat.card V : ℝ) ≤
      (G.topologicalCrossingNumber : ℝ) := by
  by_cases hV : 4 ≤ Nat.card V
  · have hnat := ackerman_linear_topologicalCrossingNumber_le_of_four_le G hV
    have h1 : ((30 * G.edgeSet.ncard : ℕ) : ℝ) ≤
        ((6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub (show 2 ≤ Nat.card V by omega)] at h1
    linarith
  · have he : G.edgeSet.ncard ≤ Nat.card V := by
      have := (two_mul_ncard_edgeSet_le G).trans
        (Nat.mul_le_mul_left _ (show Nat.card V - 1 ≤ 2 by omega))
      omega
    have h : (G.edgeSet.ncard : ℝ) ≤ Nat.card V := by exact_mod_cast he
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.card V),
      Nat.cast_nonneg (α := ℝ) G.topologicalCrossingNumber]

/-- Ackerman's crossing lemma with the constant $2000/57963$ obtained by sampling
each vertex independently with probability $6.95n/m$. -/
@[megatheorem_corollary]
theorem ackerman_sharp_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (2000 / 57963 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  have h := mul_pow_three_div_le_topologicalCrossingNumber_of_linear G
    (a := 5) (b := 139 / 6) (by norm_num) (by norm_num) hn
    (by convert hm using 2; norm_num)
    (fun S ↦ ackerman_linear_topologicalCrossingNumber_ge (G.induce S))
  convert h using 2; norm_num

/-- Ackerman's crossing lemma (Theorem 6 of the preprint). If a graph on $n > 0$ vertices
has $m ≥ 6.95n$ edges, then its crossing number is at least $m^3/(29n^2)$. -/
@[megatheorem_corollary]
theorem ackerman_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (1 / 29 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (1 / 29 : ℝ) ≤ 2000 / 57963) (by positivity)) (sq_nonneg _)).trans
    (ackerman_sharp_div_le_topologicalCrossingNumber G hn hm)

end PaperLib.SimpleGraph
