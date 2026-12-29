module

public import Kondo.WardFrame

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}

namespace Warp

@[simp] theorem signs_cons (f : D → ℝ) (x : D) (A : List D) :
    signs f (x::A) = f x*signs f A := rfl
@[simp] theorem signs_nil (f : D → ℝ) : signs f [] = 1 := rfl
@[simp] theorem signs_append (f : D → ℝ) (A B : List D) :
    signs f (A++B) = signs f A * signs f B := by simp [signs]

theorem signs_mul (f g : D → ℝ) (A : List D) :
    signs (fun i => f i*g i) A = signs f A * signs g A := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [signs_cons,ih]; ring

theorem signs_square {f : D → ℝ} (hf : ∀ i, f i * f i = 1) (A : List D) :
    signs f A * signs f A = 1 := by
  rw [← signs_mul]
  simp [hf,signs]

@[simp] theorem phase_sq (e : Warp I M) (k : Key I M) : e.phase k * e.phase k = 1 := by
  rw [phase,mul_mul_mul_comm,← mul_pow,mul_mul_mul_comm,signs_square e.tag_square,
    signs_square e.field_square,square,one_pow,one_mul,one_mul]

@[simp] theorem root_sq (e : Warp I M) (i : I) : e.root i * e.root i = 1 := by
  rw [root,mul_mul_mul_comm,square,field_square,one_mul]

theorem abs_eq_one (h : a*a=1) : |a| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,h,Real.sqrt_one]

@[simp] theorem phase_abs (e : Warp I M) (k : Key I M) : |e.phase k| = 1 :=
  abs_eq_one (e.phase_sq _)
@[simp] theorem root_abs (e : Warp I M) (i : I) : |e.root i| = 1 :=
  abs_eq_one (e.root_sq _)

theorem phase_next (e f : Warp I M) (k : Key I M) :
    (e.next f).phase k = e.phase k * f.phase (e.key k) := by
  have he : (e.next f).field = fun i => e.field i * f.field (e.fields i) :=
    funext fun i => sign_xor _ _
  have ht : (e.next f).tag = fun x => e.tag x * f.tag (e.marks x) :=
    funext fun i => sign_xor _ _
  rw [phase,he,ht,signs_mul,signs_mul,show (e.next f).parity = e.parity*f.parity
    from sign_xor _ _,mul_pow,phase,phase,key_apply]
  simp only [signs,List.map_map,List.length_map,Function.comp_def]
  ring

theorem root_next (e f : Warp I M) (i : I) :
    (e.next f).root i = e.root i * f.root (e.fields i) := by
  simp only [root,next,parity,field,sign_xor]
  ring

end Warp

end Reduction

end Kondo
