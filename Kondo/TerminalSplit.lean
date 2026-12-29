module

public import Kondo.TerminalGrid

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

theorem shutter_rows (z : Detailed E n dt T) (ht : 0 < t) :
    Mesh.Rows (panes m n dt t * panes m n dt t) (36*dt*t^4) := by
  rw [← shutter_eq]
  exact conduit_square (layer_cut E n z.step ht)

theorem secondary_cols (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Mesh.Rows (stamp dt (screen (omega m n dt) s * centered E n dt T))ᵀ (66*dt*s^2) := by
  have hn : NeZero n := ⟨z.npos.ne'⟩
  obtain ⟨ha,hb⟩ := layer_low z.temp z.step z.exact_dt hs z.near
  rw [low,← mul_assoc] at ha hb
  have he := layer_cut E n z.step hs
  rw [centered,half_product]
  apply stamp_square z.step
  · exact fun i => (rows_shift ha he (dt/2) i).trans (shift_budget z.step z.small hs hl)
  rw [transpose_add,transpose_smul,screen_sym (om_sym m n dt)]
  exact fun i => (rows_shift hb he (dt/2) i).trans (shift_budget z.step z.small hs hl)

theorem stage_by_shutter (z : Detailed E n dt T) (hs : 0 < s) :
    Matrix.of (weighted dt (stage E n dt T s)) =
    (panes m n dt s * panes m n dt s) *
      stamp dt (screen (omega m n dt) s * centered E n dt T) := by
  rw [← shutter_eq]
  have he := screen_comm (actual_comm z.temp z.step z.exact_dt hs E)
  rw [shutter,stamp_left (screen_sym (om_sym _ _ _) _) (by
    rw [mul_assoc,show centered E n dt T * screen (omega m n dt) s =
      screen (omega m n dt) s * centered E n dt T from he])]
  rfl

def resolved {I : Type} [Fintype I] [DecidableEq I] (dt : ℝ) (C : I → I → ℝ)
    (W : Matrix I I ℝ) :=
  let D := Matrix.of (weighted dt C)
  raw dt (dressing D W * D)

def lastCov (E : Levels (oneBody (cubeJ m))) (dt T s : ℝ) (V : GridV m n) :=
  resolved dt (stage E n dt T s) (unmarked (cables V))

theorem AtScale.noise (h : AtScale V dt q δ s) (z : Detailed E n dt T) :
    Noise.Gaussian (asym (lastCov E dt T s V)) (128*amp s) := by
  have hs := h.1.scale
  have hv := (h.terminal z).vectors z.step (fun t ht => shutter_rows z ht)
  have hh := asym_gauss (finalFactor z.step hs hv (secondary_cols z hs h.1.unit))
  rw [mul_assoc,← stage_by_shutter z hs,
    show 32*amp s + 32*amp s + (32*amp s + 32*amp s) = 128*amp s by ring] at hh
  exact hh

end Reduction

end Kondo
