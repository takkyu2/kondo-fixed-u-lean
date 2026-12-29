module

public import Kondo.ShellAux
public import Kondo.NoiseTable

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C A B Z : Matrix I I ℝ}
  {s t dt β a b : ℝ}

theorem diagonal_half (I : Type) [DecidableEq I] [Fintype I] (hd : 0 < dt) :
    Biframe dt ((dt/2) • (1 : Matrix I I ℝ)) 1 := by
  refine ⟨I,inferInstance,⟨⟨fun i k => if k=i then 1 else 0,
    fun j k => if k=j then 1/2 else 0,zero_le_one,?_,?_,?_⟩⟩⟩
  · intro i j
    rw [dotProduct,raw,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,sum_eq_single i]
    · rw [ite_eq_left rfl,one_mul]
      by_cases h : i=j
      · rw [ite_eq_left h,ite_eq_left h,mul_one];field_simp
      simp [h]
    · intro k _ h; simp [h]
    simp
  · intro i
    apply le_of_sq_le_sq _ zero_le_one
    simp [size_sq]
  intro i
  apply le_of_sq_le_sq _ zero_le_one
  norm_num [size_sq,ite_pow]

theorem subtract_unit {V : Type} [Fintype V] {q : Gas.Field I → ℕ} (hd : 0 < dt)
    (f : Noise.Tri V (Gas.kernel (raw dt C)) q 1) (h : Biframe dt A 9) :
    Noise.Gaussian (Gas.kernel (raw dt (halfShift dt C-A))) 22 := by
  obtain ⟨W,inst,⟨v⟩⟩ := h.sub (diagonal_half I hd)
  have he := f.difference (Gas.liftSpin v).gram (Wick.pairing_skew _)
  have hh : Gas.kernel (raw dt (halfShift dt C-A)) =
      Gas.kernel (raw dt C) - Gas.kernel (raw dt (A-(dt/2) • 1)) := by
    have h1 : raw dt (halfShift dt C-A) = raw dt C - raw dt (A-(dt/2) • 1) := by
      funext i j
      simp only [raw,halfShift,Pi.sub_apply,Matrix.sub_apply,Matrix.add_apply]
      ring
    rw [h1]
    funext i j
    exact (Gas.kernel_sub _ _ _ _).symm
  rw [hh]
  norm_num [Gas.kernel] at he ⊢
  exact he

variable {m n : ℕ} {T : ℝ} {E : Levels (oneBody (cubeJ m))}
theorem Detailed.uv (q : Detailed E n dt T) :
    let C := centered E n dt T
    Noise.Gaussian (Gas.kernel (raw dt (C-softBand (omega m n dt) C 1))) 22 := by
  have hd : Gas.rowStep T n = dt := (div_eq_iff (by exact_mod_cast q.npos.ne')).mpr
    (by rw [mul_comm,q.exact_dt])
  have hh : Gas.onGrid (selectModes (to_free E)) T n = raw dt (actual E n dt T) := by
    rw [on_grid E q.temp q.npos,hd]
  have f := Noise.table (selectModes (to_free E)) q.temp q.npos
  have h : Nonempty (Noise.Tri (Noise.Index (Cube m) n) (Gas.kernel (raw dt (actual E n dt T)))
      Noise.order 1) := hh ▸ (show Nonempty (Noise.Tri _ (Gas.kernel
        (Gas.onGrid (selectModes (to_free E)) T n)) Noise.order 1) from ⟨f⟩)
  obtain ⟨k⟩ := h
  exact subtract_unit q.step k (by simpa [amp] using q.biframe zero_lt_one le_rfl)

end Mesh

end Kondo
