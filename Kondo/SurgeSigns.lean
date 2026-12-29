module

public import Kondo.SurgeLimits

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

theorem positive_limits (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 T)) (c d : ℕ → Bool) :
    let b := fun (e : ℕ → Bool) m => Fluct.second g u (θ m) (e m) m
    (0 < liminf (b c) atTop ↔ 0 < liminf (b d) atTop) ∧
      (0 < limsup (b c) atTop ↔ 0 < limsup (b d) atTop) := by
  have h := compare_limits hg hu hc ht hθ c d
  have k := compare_limits hg hu hc ht hθ d c
  have hp := zero_le_one.trans (majorant hu ht).1
  have hx {x y : ℝ} (hy : x ≤ factor u T*y) (h : 0 < x) : 0 < y :=
    pos_of_mul_pos_right (h.trans_le hy) hp
  exact ⟨⟨hx h.1,hx k.1⟩,⟨hx h.2,hx k.2⟩⟩

def left (g u T : ℝ) (c : ℕ → Bool) :=
  liminf (fun m => Fluct.second g u T (c m) m) atTop

def right (g u T : ℝ) (c : ℕ → Bool) :=
  limsup (fun m => Fluct.second g u T (c m) m) atTop

theorem equal_sets (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (c d : ℕ → Bool) :
    {t | 0 < t ∧ 0 < left g u t c} = {t | 0 < t ∧ 0 < left g u t d} ∧
    {t | 0 < t ∧ 0 < right g u t c} = {t | 0 < t ∧ 0 < right g u t d} := by
  have hp (T : ℝ) (ht : 0 < T) :=
    positive_limits hg hu hc ht (tendsto_const_nhds (x:=T)) c d
  exact ⟨Set.ext fun t => and_congr_right fun h => (hp t h).1,
    Set.ext fun t => and_congr_right fun h => (hp t h).2⟩

end Surge

end Kondo
