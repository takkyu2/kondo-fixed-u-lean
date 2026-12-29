module

public import Kondo.CapeLinear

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

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

open Kondo.Thermo

theorem both [dv : DecidableEq V] {η : V → ℝ}
    (law : FiniteLaw A η) (ha : Aᵀ = A) (c : Bool)
    (hr : partitionQ A T false ≤ ((Fintype.card V:ℝ)+1)*partitionQ A T true)
    (H : Mild (gibbs A T false) g p) (hf : ∀ i, |f i| ≤ 1)
    (ht : 0 < t) (hl : t ≤ 2^22*g) (he : p*t^2*(Fintype.card V:ℝ) ≤ r)
    (hh : Real.log ((Fintype.card V:ℝ)+1) ≤ r) (hb : 1 ≤ r) :
    t^2 * gibbs A T c (M f*M f) ≤ 6*r^2 := by
  have hn : ∀ i, |(-f) i| ≤ 1 := by simpa only [Pi.neg_apply,abs_neg] using hf
  exact Fluctuation.square_mgf (Fluctuation.law_state law ha T c) hb
    (limit_weight law ha c hr H hf ht hl he hh) (limit_weight law ha c hr H hn ht hl he hh)

theorem variance [dv : DecidableEq V] {η : V → ℝ} {k : ℝ}
    (law : FiniteLaw A η) (ha : Aᵀ = A) (c : Bool)
    (hr : partitionQ A T false ≤ ((Fintype.card V:ℝ)+1)*partitionQ A T true)
    (H : Mild (gibbs A T false) g p) (hf : ∀ i, |f i| ≤ 1)
    (hn : 0 < (Fintype.card V:ℝ)) (hg : 0 < g) (hp : 0 < p) (hk : p ≤ k)
    (he : r ≤ (2^22*g)^2*k*(Fintype.card V:ℝ))
    (hh : Real.log ((Fintype.card V:ℝ)+1) ≤ r) (hb : 1 ≤ r) :
    gibbs A T c (M f*M f) ≤ 6*k*(Fintype.card V:ℝ)*r := by
  apply Fluctuation.optimize hb hn (by linarith) he (by positivity)
  intro s hs hl hv
  exact both law ha c hr H hf hs hl (le_trans (by gcongr) hv) hh hb

end Impulse

end Reduction

end Kondo
