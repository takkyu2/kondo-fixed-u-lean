module

public import Kondo.LadderPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable [Fintype I]

omit [Fintype I] in
theorem wires_eval (X : Poly I M) (l : Link I M → ℝ) :
    evalF (wires X) l = evalF X (fun k => match k.2 with
      | [i] => l (k.1,i)
      | _ => 0) := by
  let f (k : Key I M) := match k.2 with
    | [i] => l (k.1,i)
    | _ => 0
  change evalF (wires X) l = evalF X f
  rw [← show evalF (embedWire (wires X)) f = evalF (wires X) l from embed_eval _ _,
    wire_recover,evalF_filter]
  apply evalF_same
  rintro ⟨m,_|⟨a,_|⟨b,B⟩⟩⟩ _ <;> simp [f]

omit [Fintype I] in
theorem cables_add (P Q : I → Poly I M) : cables (P+Q) = cables P + cables Q := by
  funext i
  ext k
  rcases k with ⟨m,j⟩
  simp only [cables,wires_at,Pi.add_apply,Finsupp.add_apply]

theorem cables_mix (A : Matrix I I ℝ) (P : I → Poly I M) :
    cables (mix A P) = onLeft A (cables P) := by
  funext i
  apply evalF_ext
  intro l
  simp only [cables,wires_eval,mix_eval A,left_eval]

theorem cables_push (U : Matrix I I ℝ) (P : I → Poly I M) (hu : Uᵀ = U) :
    cables (push U P) = onLeft U (cables P) := by
  change cables (mix Uᵀ P) = _
  rw [hu,cables_mix]

theorem cables_wind (W : I → Wire I M) (H : Matrix I I ℝ) (P : I → Poly I M) :
    cables (wind W H P) = joinedWire W H (cables P) := by
  funext i
  apply evalF_ext
  intro l
  simp only [cables,wires_eval,wind_eval W H,joinedWire_eval,extendMark,paste]

theorem cables_letter (W : I → Wire I M) (U : Matrix I I ℝ) :
    cables (wind W U letter) = onRight W U := by
  funext i
  apply evalF_ext
  intro l
  simp only [cables,wires_eval,wind_eval W U,letter,evalF_single,extendMark,right_eval,
    List.nil_append,one_mul]

end Reduction

end Kondo
