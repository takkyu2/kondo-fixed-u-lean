module

public import Kondo.ChronoTest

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

open Event

variable {l : List (Event X V)} {ω : Op V →ₗ[ℝ] ℝ}
  {C : Gas.Field X → Gas.Field X → ℝ}

def rowRead (ω : Op V →ₗ[ℝ] ℝ) (π : X → V) (F : X → X → ℝ) (dt g u : ℝ)
    (l : List (Event X V)) (S : Op V) (W : List (Gas.Field X)) :=
  expand id (slotsOf l) dt g u 0 (markedCov F (slotsOf l))
    (observe ω π l S) (inputs l ++ W)

theorem read_bulk (hi : i ∉ slotsOf l) (hw : Off i (inputs l ++ W)) :
    let R := rowRead ω π F dt g u l
    rowRead ω π F dt g u (bulk i::l) S W =
      localForm (dt*u) i (R S) W +
        ∑ a, exchangeAmp X g dt i a * ∑ b, sg (axis a) b *
          R (atSite (π i) (pauli (axis a)) * S) (legPair i a b ++ W) := by
  intro R
  have hc := marked_flip F (slotsOf l)
  let P := expand id (slotsOf l) dt g u 0 (markedCov F (slotsOf l))
  have hh (D : Op V) (Y : List (Gas.Field X)) (hy : (-1:ℝ)^Y.length = 1) :
      P (observe ω π l D) (Y++(inputs l++W)) = R D (Y++W) := by
    have h := expand_skew (dt:=dt) (g:=g) (φ:=0) _ id u (slotsOf l) hc (observe ω π l D) Y (inputs l) W
    rw [pow_mul,hy,one_pow,one_mul,List.append_assoc,List.append_assoc] at h
    exact h
  have hv := observe_step (dt:=dt) (g:=g) (u:=u) (S:=S) (π:=π) (ω:=ω)
    (C:=Tied.both i (markedCov F (slotsOf l))) hi
  rw [rowRead,show slotsOf (bulk i::l) = i::slotsOf l from rfl,
    show inputs (bulk i::l) = inputs l from rfl,
    show markedCov F (i::slotsOf l) = Tied.both i (markedCov F (slotsOf l)) from rfl,
    expand_eval (both_flip hc i)]
  simp only [Pi.zero_apply,zero_mul,zero_add,hv.1,hv.2,local_form hc hi hw,local_cross hc hi hw,
    spinTag,localForm]
  have hx (s : Bool) : (-1:ℝ)^(countPair i s).length = 1 := by norm_num [countPair]
  have ht (a b) : (-1:ℝ)^(legPair i a b).length = 1 := by norm_num [legPair]
  have hz : (-1:ℝ)^(quartet i).length = 1 := by norm_num [quartet]
  unfold P at hh
  simp only [hh _ _ (hx _),hh _ _ hz,hh _ _ (ht _ _)]
  rfl

end Chrono

end Reduction

end Kondo
