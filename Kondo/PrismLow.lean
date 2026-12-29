module

public import Kondo.PrismPairs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

theorem Lab.pairs_flip (l : Pick V n) : (z.pairs l)ᵀ = -z.pairs l := by
  ext i j
  exact (z.alternating l).pair j i []

theorem Lab.shaded [Nonempty V] {A : Matrix (Slot V n) (Slot V n) ℝ}
    (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) (he : Even n)
    (ha : 0 ≤ a) (hx : ∀ i, Light (damp V (z.dt n)) a (mist A i))
    (l : Pick V n) (hl : l.length ≤ 1) :
    Cells (conduit A * z.pairs l) (z.mass * a + z.small 3 n (damp V (z.dt n))) := by
  intro i j
  have ht := z.short_pair (l:=l) hn hm he (damp_nn _ _) ha (hx i) j (r := 3) (by omega)
  rw [mist_conduit] at ht
  rw [Matrix.mul_apply]
  have hv (k : Strand V n) : z.pairs l k j = -z.value l [j,k] :=
    (z.alternating l).pair k j []
  simp only [hv,mul_neg,sum_neg_distrib,abs_neg]
  exact ht

end Chrono

end Reduction

end Kondo
