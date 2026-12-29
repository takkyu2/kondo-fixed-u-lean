module

public import Kondo.LadderSites
public import Kondo.ChainPhysical

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X M : Type} [Fintype X] [AddCommGroup X] {π : M → X} {D : X → X → ℝ}
  {n : ℕ} {q l s a b dt : ℝ} {Z : Gas.Field (Fin n × X) → Wire (Gas.Field (Fin n × X)) M}
  {H : Matrix (Gas.Field (Fin n × X)) (Gas.Field (Fin n × X)) ℝ}

omit [Fintype X] [AddCommGroup X] in
theorem field_pin {A : Matrix (Fin n × X) (Fin n × X) ℝ} (hd : 0 < dt)
    (h : TimePin A a) (ha : 0 ≤ a) :
    FieldPin (Matrix.of (weighted dt (packet dt A))) a := by
  rintro ⟨o,i,z⟩ v y x
  have he (e : ℝ) : dt*(e/dt) = e := mul_div_cancel₀ _ hd.ne'
  cases o <;> cases v <;> by_cases hy : z = y <;>
    simp [weighted,packet,Gas.kernel,pairing,Gas.diagonalSpin,raw,hy,he,ha,eq_comm (a:=y) (b:=z)] <;>
    first | exact (h _ _).1 | exact (h _ _).2

open Kondo.DOS

variable {m : ℕ} {T : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem first_pin (z : Detailed E n dt T) :
    FieldPin (Matrix.of (weighted dt (hard E n dt T (descend 1)))) 128 := by
  apply field_pin z.step _ (by norm_num)
  have hx := z.pin
  have ht := descend_pos zero_lt_one
  have hl := descend_le zero_lt_one
  have he := hx.sub ((z.soft_pin ht hl).sub (z.soft_pin zero_lt_one le_rfl))
  rw [sub_sub_sub_cancel_right] at he
  exact he.mono (by linarith only [hl])

theorem grid_pin (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    FieldPin (Matrix.of (weighted dt (band E n dt T s (descend s)))) (128*s) :=
  field_pin z.step ((z.shell_pin hs hl (descend_pos hs) (descend_le hs)).mono
    (by linarith)) (by positivity)

end Reduction

end Kondo
