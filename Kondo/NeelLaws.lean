module

public import Kondo.NeelExtrema

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CubicTail

open Bragg

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ} {g u T : ℝ}

def lower (g u T : ℝ) := liminf (Fluct.second g u T false) atTop

def upper (g u T : ℝ) := limsup (Fluct.second g u T false) atTop

set_option exponentiation.threshold 1024

variable (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)

include hg hl hu hu'

theorem laws (ht : 0 < T) :
    0 ≤ lower g u T ∧ lower g u T ≤ upper g u T ∧
      upper g u T ≤ cubeMagnetization g u T ^ 2 ∧
      (T ≤ g^2/160 → 0.0004 ≤ lower g u T) := by
  let ω := fun m => state m g u T
  have hw : ∀ m, State (ω m) := fun m => legal m g u ht
  have ha : ∀ᶠ m in atTop, 0 ≤ Fluct.second g u T false m :=
    Eventually.of_forall fun m => (bounds (hw m)).1
  have hb : ∀ᶠ m in atTop, Fluct.second g u T false m ≤ 1/4 :=
    Eventually.of_forall fun m => (bounds (hw m)).2
  have hn := isBoundedUnder_of_eventually_ge ha
  have hc := isBoundedUnder_of_eventually_le hb
  refine ⟨le_liminf_of_le hc.isCoboundedUnder_ge ha,liminf_le_limsup hc hn,?_,?_⟩
  · by_contra! he
    obtain ⟨e,he,hb'⟩ := exists_between he
    apply hb'.not_ge
    apply limsup_le_of_le hn.isCoboundedUnder_le
    filter_upwards [Fluct.upper hg.le hu ht (tendsto_const_nhds (x:=T)) he] with m hm
    exact (hm false).le
  intro hs
  apply le_liminf_of_le hc.isCoboundedUnder_ge
  filter_upwards [(cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).1] with m hm
  exact hm T ht hs

end CubicTail

end Kondo
