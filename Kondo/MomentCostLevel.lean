module

public import Kondo.MomentCostSlope
public import Kondo.FixedAmplitude
public import Kondo.FixedTransition

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

variable {a b : ℝ}

def level (g u a : ℝ) := {t : ℝ | 0 < t ∧ a ≤ cubeMagnetization g u t}
def top (g u a : ℝ) := sSup (level g u a)

set_option exponentiation.threshold 1024

theorem base (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ha : a ≤ 0.02) :
    g^2/160 ∈ level g u a :=
  ⟨by positivity,ha.trans ((cube_fixed_u_amplitude g u _ hg hl.le hu hu'
    (by positivity)).1 le_rfl)⟩

theorem cap (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ha : 0 < a)
    (h : T ∈ level g u a) : T ≤ 0.141*g^2/a^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h.2 2) h.1.le).trans
    (envelope hg hl hu hu' h.1)

theorem attained (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ha : a ∈ Set.Ioc (0:ℝ) 0.02) :
    IsGreatest (level g u a) (top g u a) := by
  have h0 := base hg hl hu hu' ha.2
  have hb : BddAbove (level g u a) := ⟨_,fun _ ht => cap hg hl hu hu' ha.1 ht⟩
  have ht : 0 < top g u a := h0.1.trans_le (le_csSup hb h0)
  refine ⟨⟨ht,?_⟩,fun _ h => le_csSup hb h⟩
  by_contra! h
  have hn := magnetic_upper hg.le hu ht a h
  have hh : top g u a ∈ closure (level g u a) := csSup_mem_closure ⟨_,h0⟩ hb
  obtain ⟨_,hx,hy⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually hn).exists
  exact hy.not_ge hx.2

end MomentCost

end Kondo
