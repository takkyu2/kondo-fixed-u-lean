module

public import Kondo.CubeSpinLimits
public import Kondo.FixedNeelLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

theorem left_nn (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool) :
    0 ≤ left g u T c := by
  have hb := Eventually.of_forall (f:=atTop) (fun m => Kubo.size hg hu ht (c m) m)
  have hh := isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2.2.1)
  exact le_liminf_of_le hh.isCoboundedUnder_ge (hb.mono fun _ h => h.1.trans h.2.1)

set_option exponentiation.threshold 1024

theorem realize (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 < u) (hu' : u ≤ 1/2^253)
    (c : ℕ → Bool) (p : ℝ → ℝ)
    (hp : ∀ t, 0 < t → p t ∈ Set.Icc (left g u t c) (right g u t c)) :
    ∃ q : ℝ → ℝ, (∀ t, 0 < t → q t ∈ Set.Icc (CubicTail.lower g u t) (CubicTail.upper g u t)) ∧
      CubicTail.ordered q = CubicTail.ordered p ∧
      {t | 0 < t ∧ q t = 0} = {t | 0 < t ∧ p t = 0} := by
  let q := fun t => if 0 < p t then CubicTail.upper g u t else CubicTail.lower g u t
  have hq (t : ℝ) (ht : 0 < t) :
      q t ∈ Set.Icc (CubicTail.lower g u t) (CubicTail.upper g u t) := by
    have h := (CubicTail.laws hg hl hu.le hu' ht).2.1
    unfold q
    split
    · exact ⟨h,le_rfl⟩
    exact ⟨le_rfl,h⟩
  have hc : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  have he (t : ℝ) (ht : 0 < t) : 0 < q t ↔ 0 < p t := by
    have h := positive_limits hg.le hu hc ht (tendsto_const_nhds (x:=t)) c (fun _ => false)
    unfold q
    split
    · exact iff_of_true (h.2.mp (lt_of_lt_of_le (by assumption) (hp t ht).2)) (by assumption)
    exact ⟨fun h' => lt_of_lt_of_le (h.1.mpr h') (hp t ht).1,fun h' => by contradiction⟩
  refine ⟨q,hq,Set.ext (fun t => and_congr_right (he t)),
    Set.ext fun t => and_congr_right fun ht => ?_⟩
  have hn := (left_nn hg.le hu.le ht c).trans (hp t ht).1
  have hm := (CubicTail.laws hg hl hu.le hu' ht).1.trans (hq t ht).1
  exact ⟨fun h => le_antisymm (le_of_not_gt fun hp => ((he t ht).mpr hp).ne' h) hn,
    fun h => le_antisymm (le_of_not_gt fun hq => ((he t ht).mp hq).ne' h) hm⟩

end Surge

end Kondo
