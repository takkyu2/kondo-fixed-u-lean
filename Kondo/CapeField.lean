module

public import Kondo.CapeBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

variable {p : ℝ}

open Kondo.Thermo Kondo.OrderingField

variable {m : ℕ} {o : Cube m → ℕ} {f : Cube m → ℝ} {g u T r k : ℝ}

set_option exponentiation.threshold 650

theorem law (d : FixedRange g u) (ho : Function.Injective o) :
    FiniteLaw (H o (cubeJ m) g u) cubeColor :=
  bipartite_finite _ _ _ g u ho cube_symm (cube_bip m) cube_connected d.pos d.nn

theorem thermal (d : FixedRange g u) (ho : Function.Injective o) (T : ℝ) (c : Bool) :
    State (gibbs (H o (cubeJ m) g u) T c) :=
  Fluctuation.law_state (law d ho) (H_trans _ _ _ _ cube_symm) T c

theorem estimate {κ : ℝ} (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (ht : 0 < T) (hp : 0 < p) (hx : 2^23*g + κ*g^2/T + 1/4 ≤ p/2) (ho : Function.Injective o)
    (c : Bool) (hf : ∀ i, |f i| ≤ 1) (hk : p ≤ k)
    (he : 1+Real.log ((Fintype.card (Cube m):ℝ)+1) ≤ (2^22*g)^2*k*(Fintype.card (Cube m):ℝ)) :
    let n := (Fintype.card (Cube m):ℝ)
    gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ 6*k*n*(1+Real.log (n+1)) := by
  intro n
  have hg := d.pos
  have hn : 0 < n := Cubic.volume m
  have hr : 1 ≤ 1+Real.log (n+1) := le_add_of_nonneg_right
    (Real.log_nonneg (by linarith only [hn]))
  exact variance (law d ho) (H_trans _ _ _ _ cube_symm) c
    (SpinSign.bound ho cube_symm (cube_bip m) hg.le d.nn ht)
    (mild d hc hx ho ht) hf hn hg hp hk he (by linarith only) hr

theorem squared (d : FixedRange g u) (hc : 2^82*g^2 ≤ T) (ho : Function.Injective o)
    (c : Bool) (hf : ∀ i, |f i| ≤ 1) (hk : 0.502 ≤ k)
    (he : 1+Real.log ((Fintype.card (Cube m):ℝ)+1) ≤ (2^22*g)^2*k*(Fintype.card (Cube m):ℝ)) :
    let n := (Fintype.card (Cube m):ℝ)
    gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ 6*k*n*(1+Real.log (n+1)) := by
  have hg := d.pos
  have ht : 0 < T := (show 0 < 2^82*g^2 by positivity).trans_le hc
  refine estimate d (Curie.hot hc) ht (by norm_num : (0:ℝ) < 0.502) ?_ ho c hf hk he
  have he := Curie.relative d hc ht (le_refl (2^23*g*T))
  rw [add_div,mul_div_cancel_right₀ _ ht.ne'] at he
  linarith only [he]

end Impulse

end Reduction

end Kondo
