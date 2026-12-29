module

public import Kondo.ChronoLayer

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

def Emits (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ) (T dt g u : ℝ)
    (F : X → X → ℝ) (l : List (Event X V)) :=
  ∀ ⦃W S⦄, Only S → Guide π τ (places l) W → (-1:ℝ)^(inputs l ++ W).length = 1 →
    let ν := gibbs (kinetic o J) T false
    rowRead ν π F dt g u l S W =
      ν (backwards (action o J π τ dt g u) l * (evalWord o J π τ W * S))

theorem insert_even (he : (-1:ℝ)^(U++W).length = 1) (A : List (Gas.Field X))
    (ha : (-1:ℝ)^A.length = 1) : (-1:ℝ)^(U++(A++W)).length = 1 := by
  rw [List.length_append,pow_add] at he
  rw [List.length_append,List.length_append,pow_add,pow_add (m:=A.length),ha,one_mul,he]

theorem Emits.form (h : Emits o J π τ T dt g u F l)
    (hz : (i::places l).Pairwise (earlier π τ))
    (hs : Only S) (hw : Guide π τ (i::places l) W) (he : (-1:ℝ)^(inputs l ++ W).length = 1) :
    let ν := gibbs (kinetic o J) T false
    localForm (dt*u) i (rowRead ν π F dt g u l S) W =
      ν (backwards (action o J π τ dt g u) l *
        (tiedPoly o J π τ (dt*u) i * (evalWord o J π τ W * S))) := by
  intro ν
  have hp (s : Bool) := h hs (hw.pair hz s s)
    (insert_even he (countPair i s) (by norm_num [countPair]))
  have hf := h hs (hw.four hz) (insert_even he (quartet i) (by norm_num [quartet]))
  change ∀ s, rowRead ν π F dt g u l S (countPair i s ++ W) =
    ν (backwards (action o J π τ dt g u) l * (evalWord o J π τ (countPair i s ++ W)*S)) at hp
  unfold ν at hp ⊢
  rw [localForm,h hs hw.tail he,hp,hp,hf]
  simp only [tiedPoly,eval_append,add_mul,sub_mul,one_mul,smul_mul_assoc,mul_add,mul_sub,
    mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul,mul_assoc]

end Chrono

end Reduction

end Kondo
