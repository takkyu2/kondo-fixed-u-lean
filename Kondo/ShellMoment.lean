module

public import Kondo.ShellReady
public import Kondo.ShellEdge
public import Kondo.MeshFinish

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

/-- A mesh which is fine enough to treat all positive masses at once. -/
structure Detailed (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) : Prop where
  npos : 0 < n
  temp : 0 < T
  small : dt ≤ 1
  step : 0 < dt
  exact_dt : (n:ℝ)*dt = 1/T
  near : ∀ k, Near dt (E.e k)
  fine : ∀ x, Close (clockD m n dt) (hop m n) (actual E n dt T)
    (diagonal (meshDist dt x)) dt

theorem detailed_grid (E : Levels (oneBody (cubeJ m))) (ht : 0 < T) :
    ∀ᶠ n in atTop, Detailed E n (Gas.rowStep T n) T := by
  filter_upwards [eventually_gt_atTop 0,(step_limit ht).eventually (grid_local E ht)]
    with n hn h
  let _ : NeZero n := ⟨hn.ne'⟩
  exact ⟨hn,ht,h.2.1,Gas.step_pos ht hn,Gas.step_exact _ hn,h.1,
    h.2.2 n (Gas.step_pos ht hn) (Gas.step_exact T hn)⟩

def momentMatrix {I : Type} (d : I → I → ℝ) (A : Matrix I I ℝ) :=
  Matrix.of fun i j => d i j * A i j

def centered (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) :=
  halfShift dt (actual E n dt T)

theorem Detailed.moment (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    let C := centered E n dt T
    let A := C - softBand (omega m n dt) C s
    schur A ≤ 676/s ∧ schur (momentMatrix (meshDist dt) A) ≤ 2^20/s^3 := by
  let _ : NeZero n := ⟨q.npos.ne'⟩
  have hh (x : MeshBox m n) :=
    (physical_local q.step x).window (q.fine x) q.step q.small hs hl
  exact ⟨(hh (0,0)).1,deriv_dist (meshDist dt) (meshDist_diag dt)
    (meshDist_pos q.step) (meshDist_sym dt) (fun i => (hh i).2) (by positivity)⟩

theorem Detailed.interval (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (ht : 0 < t) (ht' : t ≤ s) :
    let A := highShell (omega m n dt) (centered E n dt T) s t
    schur A ≤ 676/t ∧ schur (momentMatrix (meshDist dt) A) ≤ 2^22/t^3 := by
  let _ : NeZero n := ⟨q.npos.ne'⟩
  have hh (x : MeshBox m n) :=
    (physical_local q.step x).shell (q.fine x) q.step q.small hs hl ht ht'
  exact ⟨(hh (0,0)).1,deriv_dist (meshDist dt) (meshDist_diag dt)
    (meshDist_pos q.step) (meshDist_sym dt) (fun i => (hh i).2) (by positivity)⟩

end Mesh

end Kondo
