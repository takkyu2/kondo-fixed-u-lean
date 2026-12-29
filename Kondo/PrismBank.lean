module

public import Kondo.PrismChoice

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

variable {E : Levels (oneBody (cubeJ m))} {W : GridV m n} {L : GridR m n}
  {y : Lab (Cube m)}

set_option exponentiation.threshold 2048 in
theorem Data.shade (h : Data y E q δ n) (hz : y.quiet n) :
    ∃ P : Pane (Cube m) n, Shade y P := by
  obtain ⟨hs,hl⟩ := level₂_ok
  refine ⟨conduit (blur m n (y.dt n) level₂),?_,?_,?_,?_⟩
  · rw [h.modes n h.detail.npos]
    exact gate_blur h.detail hs hl
  · rw [h.modes n h.detail.npos]
    exact (blur_cells h.detail hs hl).mono level₂_amp.2
  · intro l hr
    have he := y.shaded_both h.detail.npos hz.1 h.even
      (by unfold amp;positivity : 0 ≤ 2048*amp level₂) (beam_blur h.detail hs hl) l hr
    exact he.mono (le_trans (add_le_add (mul_le_mul_of_nonneg_left level₂_amp.1 y.mass_pos.le)
      hz.2) (by linarith only [y.mass_pos]))
  intro d i j k l
  have hm := y.mass_pos
  have ha : 0 ≤ 2048*amp level₂ := by unfold amp; positivity
  have he := y.short_rows (l:=[d]) (W:=[i,j,k,l]) (r:=5) h.detail.npos hz.1 h.even
    (damp_nn _ _) ha (beam_blur h.detail hs hl) (by norm_num) le_rfl
  have hb := pow_le_pow_left₀ (sq_nonneg _) level₂_amp.1 2
  rw [← pow_mul] at hb
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd] at he
  norm_num at hb
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left hb hm.le,hz.2,hm])

end Chrono

end Reduction

end Kondo
