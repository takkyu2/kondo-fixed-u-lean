module

public import Kondo.RetreatRate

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

variable {I M L : Type} [Fintype I] [Fintype M] {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

theorem safe_back (h : Effective W dt F R K V) (hd : Division K D C U)
    (hr : Solved dt C U H q δ s V P Q) (hq : 0 < q) (hs : 0 < s) (hu : 16 ≤ q*s)
    (hb : 0 ≤ b) (hz : |W [] (pf F)| ≤ b * ratio q s)
    (ha : Safe q (descend s) b (terminalPrice (descend s)) (unfoldWeight W F (mult R U) D id)) :
    Safe q s b (highPrice s) (unfoldWeight W F R K id) := by
  constructor
  · intro m X he
    obtain ⟨Z,hz,hp,hx⟩ := shift_word h hd hr he
    rw [hx]
    exact insert_eval hz (by positivity) hp (fun _ hk => ha.extra hs hb hu hk m)
  intro X he
  obtain ⟨Z,hz',hp,hx⟩ := shift_word h hd hr he
  rw [hx]
  exact insert_eval hz' (mul_nonneg hb (ratio_pos hq hs).le) hp
    (fun _ hk => ha.empty hq hs hb hu (by rw [unfold_empty]; exact hz) hk)

end Chrono

end Reduction

end Kondo
