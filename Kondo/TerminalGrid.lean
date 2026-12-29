module

public import Kondo.TerminalHigh
public import Kondo.TerminalFactor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U R : GridR m n} {V P Q : GridV m n}
  {D : Cube m → Cube m → ℝ}

theorem zero_tickets (m : ℕ) : TicketMap (0 : Cube m → Cube m → ℝ) :=
  ⟨by simp,by simp⟩

theorem AtScale.terminal (h : AtScale V dt q δ s) (z : Detailed E n dt T) :
    Terminal (panes m n dt) (Matrix.of (weighted dt (stage E n dt T s)))
      (unmarked (cables V)) s (1/T) := by
  have hn : NeZero n := ⟨z.npos.ne'⟩
  have hw := h.2 (zero_tickets m)
  have hs := h.1.scale
  have ht := z.temp
  have hp := physical m z.step z.exact_dt
  have hk := om_peak m n dt
  have hg (t : ℝ) (ht' : 0 < t) := window_comm hk hs ht'
    (actual_comm ht z.step z.exact_dt ht' E)
  have hu (t : ℝ) : (Mesh.cut (omega m n dt) t)ᵀ = Mesh.cut (omega m n dt) t := by
    rw [Mesh.cut,transpose_smul,green_sym (om_sym m n dt)]
  refine ⟨physical_screens z,hs,by positivity,
    ⟨12*(1/T),by positivity,fun _ hl => conduit_le (window_smooth hp hl)⟩,
    ⟨2+schur (omega m n dt),add_nonneg (by norm_num) (schur_pos _),?_⟩,
    fun t h' => stamp_comm (hu t) (hg t h') dt,hw.commute,?_,?_,?_,?_⟩
  · intro t ht'
    rw [panes,conduit_gap]
    exact conduit_le (window_tail hp ht')
  · exact (stamp_le z.step (z.complete hs h.1.unit).2.1).trans
      (by linarith only [show 0 < 1/T by positivity])
  · intro t ht'
    exact stamp_upper (hu t) (hg t ht') z.step
      (window_soft hp (z.fine (0,0)).toReady hk z.step z.small hs h.1.unit ht')
  · have hd := h.1.pos
    have he := hw.raw.unmarked (by positivity)
      (hw.price.fee hw.account hw.scale) (price_nil _ _ _)
    exact he.trans (by linarith only [mul_le_mul_of_nonneg_right h.1.small hs.le,hs])
  intro t ht'
  exact (hw.single (physical_screens z) ht').trans
    (by linarith only [mul_le_mul_of_nonneg_right h.1.small ht'.le,ht'])

end Reduction

end Kondo
