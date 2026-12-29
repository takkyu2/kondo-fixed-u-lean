module

public import Kondo.RateSchur
public import Kondo.SiteRGBase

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

variable {m n : ℕ} {dt T s t r p q e a u g : ℝ} {E : Levels (oneBody (cubeJ m))}

abbrev Place (m n : ℕ) := Gas.Field (MeshBox m n)
abbrev Marked (m n : ℕ) := Token (MeshBox m n)

def ranges (dt e : ℝ) : Place m n → Place m n → ℝ :=
  liftedDist (meshDist dt) e

theorem mesh_travel (hd : 0 < dt) : Travel (meshDist (m:=m) (n:=n) dt) :=
  ⟨meshDist_pos hd,meshDist_diag _,meshDist_sym _,meshDist_tri hd⟩

theorem ranges_travel (hd : 0 < dt) (he : 0 ≤ e) :
    Travel (ranges (m:=m) (n:=n) dt e) := (mesh_travel hd).lift he

def start (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) :=
  packet dt (centered E n dt T)

def stage (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T s : ℝ) :=
  packet dt (softBand (omega m n dt) (centered E n dt T) s)

def hard (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T t : ℝ) :=
  packet dt (centered E n dt T - softBand (omega m n dt) (centered E n dt T) t)

def band (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T s t : ℝ) :=
  packet dt (highShell (omega m n dt) (centered E n dt T) s t)

def shutter (m n : ℕ) (dt s : ℝ) :=
  conduit (screen (omega m n dt) s)

theorem uv_split (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T t : ℝ) :
    Division (start E n dt T) (stage E n dt T t) (hard E n dt T t) (identityRow _) := by
  refine ⟨packet_flip _ _,?_⟩
  intro i j
  have hh := packet_add dt (centered E n dt T - softBand (omega m n dt)
    (centered E n dt T) t) (softBand (omega m n dt) (centered E n dt T) t)
  rw [sub_add_cancel] at hh
  simp [start,hard,stage,identityRow,hh]

theorem grid_split (z : Detailed E n dt T) (hs : 0 < s) (t : ℝ) :
    Division (stage E n dt T s) (stage E n dt T t) (band E n dt T s t) (shutter m n dt s) :=
  by
    unfold stage band shutter
    apply packet_split
    rw [(z.slice hs).1]
    exact split_shell (actual_comm z.temp z.step z.exact_dt hs E) t

variable {V : Place m n → Poly (Place m n) (Marked m n)}

theorem uv_minor (q : Detailed E n dt T) (ht : 0 < t) (hl : t ≤ 1) :
    Noise.Gaussian (hard E n dt T t) 36 := by
  have hd : Gas.rowStep T n = dt := (div_eq_iff (by exact_mod_cast q.npos.ne')).mpr
    (by rw [mul_comm,q.exact_dt])
  have hh : Gas.onGrid (selectModes (to_free E)) T n = raw dt (actual E n dt T) := by
    rw [on_grid E q.temp q.npos,hd]
  have f := Noise.table (selectModes (to_free E)) q.temp q.npos
  have h : Nonempty (Noise.Tri (Noise.Index (Cube m) n) (Gas.kernel (raw dt (actual E n dt T)))
      Noise.order 1) := hh ▸ (show Nonempty (Noise.Tri _ (Gas.kernel
        (Gas.onGrid (selectModes (to_free E)) T n)) Noise.order 1) from ⟨f⟩)
  obtain ⟨k⟩ := h
  have hx := subtract_unit q.step k ((q.biframe ht hl).mono
    (by simpa [amp] using mul_le_mul_of_nonneg_left (amp_mono ht hl) (by norm_num : (0:ℝ) ≤ 9)))
  intro J p K hK W
  exact (hx hK W).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem uv_permit (z : Detailed E n dt T) (ht : 0 < t) (hl : t ≤ 1) (he : 0 ≤ e)
    (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) (hw : p ≤ r/4)
    (hv : Localized V (ranges dt e) q (36+r) a) (ha : 0 ≤ a)
    (hk : (676/t+e*(2^22/t^3))*a ≤ r/4) :
    Permit (hard E n dt T t) (identityRow _) (joined dt (hard E n dt T t) V)
      (ranges dt e) 36 r p q := by
  obtain ⟨hc,hm⟩ := z.moment ht hl
  have hh : schur (momentMatrix (meshDist dt) (centered E n dt T -
      softBand (omega m n dt) (centered E n dt T) t)) ≤ 2^22/t^3 :=
    hm.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  refine permit_of_rows (packet_flip _ _) (uv_minor z ht hl) (by norm_num) hr hp hq
    (ranges_travel z.step he) (s:=1) ?_ (by simpa using hw)
    (packet_rows z.step (mesh_travel z.step) he hc hh) hv ha hk
  intro i
  simp [identityRow,apply_ite abs,ite_mul,(ranges_travel z.step he).diag]

theorem grid_permit (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (ht : 0 < t) (ht' : t ≤ s) (he : 0 ≤ e)
    (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) (hw : (1+e*(912/s))*p ≤ r/4)
    (hv : Localized V (ranges dt e) q (36*amp s+r) a) (ha : 0 ≤ a)
    (hk : (676/t+e*(2^22/t^3))*a ≤ r/4) :
    Permit (band E n dt T s t) (shutter m n dt s) (joined dt (band E n dt T s t) V)
      (ranges dt e) (36*amp s) r p q := by
  obtain ⟨hc,hm⟩ := z.interval hs hl ht ht'
  obtain ⟨_,hu,hv'⟩ := z.slice hs
  exact permit_of_rows (packet_flip _ _) (z.gaussian hs hl ht ht') (by unfold amp; positivity)
    hr hp hq (ranges_travel z.step he)
    (conduit_rows (mesh_travel z.step) he hu hv') hw
    (packet_rows z.step (mesh_travel z.step) he hc hm) hv ha hk

end Reduction

end Kondo
