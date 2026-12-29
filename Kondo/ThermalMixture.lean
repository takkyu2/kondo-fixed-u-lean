module

public import Kondo.ThermalPlane

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {g u T S a b : ℝ}

theorem positive_mix (ht : 0 < T) (hs : 0 < S) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a + b = 1) : 0 < a*T + b*S := by
  rcases lt_or_eq_of_le ha with hx | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos hx ht) (mul_nonneg hb hs.le)
  rw [zero_add] at hw
  rwa [hw,zero_mul,zero_add,one_mul]

theorem mix (ht : 0 < T) (hs : 0 < S) (g u h k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a+b=1) (m : ℕ) :
    a*density g u T h m + b*density g u S k m ≤
      density g u (a*T+b*S) (a*h+b*k) m := by
  obtain ⟨r,_,he⟩ := finite_plane (positive_mix ht hs ha hb hw) g u (a*h+b*k) m
  have hj := add_le_add (mul_le_mul_of_nonneg_left (he T ht h) ha)
    (mul_le_mul_of_nonneg_left (he S hs k) hb)
  refine hj.trans (le_of_eq ?_)
  generalize density g u (a*T+b*S) (a*h+b*k) m = X
  generalize moment g u (a*T+b*S) (a*h+b*k) m = Y
  linear_combination (X+(a*h+b*k)*Y+(a*T+b*S)*r)*hw

theorem bulk_concave (hg : 0 ≤ g) (hu : 0 ≤ u) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1} (fun p => freeBulk g u p.1 p.2) := by
  constructor
  · rintro ⟨T,h⟩ ht ⟨S,k⟩ hs a b ha hb hw
    exact positive_mix ht hs ha hb hw
  rintro ⟨T,h⟩ ht ⟨S,k⟩ hs a b ha hb hw
  change 0 < T at ht
  change 0 < S at hs
  change a*freeBulk g u T h+b*freeBulk g u S k ≤ freeBulk g u (a*T+b*S) (a*h+b*k)
  rw [bulk_eq hg hu ht,bulk_eq hg hu hs,bulk_eq hg hu (positive_mix ht hs ha hb hw)]
  exact le_of_tendsto_of_tendsto
    (((limit_law ht g u h).const_mul a).add ((limit_law hs g u k).const_mul b))
    (limit_law (positive_mix ht hs ha hb hw) g u _)
    (Eventually.of_forall (mix ht hs g u h k ha hb hw))

end Tiling

end Kondo
