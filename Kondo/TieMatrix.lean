module

public import Kondo.TieRecords

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

variable {V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {E : Levels (oneBody J)}
  {F : X → X → ℝ} {U : V → Mono}

def tiedPoly (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (u : ℝ) (x : X) : Op V :=
  (1-u/4) • (1:Op V) + (u/2) •
    (evalWord o J π τ (countPair x true) + evalWord o J π τ (countPair x false)) -
    u • evalWord o J π τ (quartet x)

def tiedFactor (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (G : X → Dir → ℝ) (φ : X → ℝ) (u : ℝ) (x : X) : Op V :=
  tiedPoly o J π τ u x + (φ x • (tiedPoly o J π τ u x * atSite (π x) (pauli (spinTag none))) +
    ∑ a, G x a • ∑ b, sg (axis a) b • vertexMat o J π τ x a b)

theorem row_tied (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (π : X → V) (τ : X → ℝ)
    (G : X → Dir → ℝ) (φ : X → ℝ) (u : ℝ) (x : X) (Y : Op V) (W : List (Gas.Field X))
    (U : V → Mono) :
    let ω := gibbs (kinetic o J) T false
    let P := tiedPoly o J π τ u x
    ω (Y * tiedFactor o J π τ G φ u x * (evalWord o J π τ W * Gas.packet U)) =
      ω (Y * (P * (evalWord o J π τ W * Gas.packet U))) +
      (φ x * ω (Y * (P * (evalWord o J π τ W * Gas.packet (Gas.attach π x none U)))) +
        ∑ a, G x a * ∑ b, sg (axis a) b * ω
          (Y * (evalWord o J π τ (legPair x a b ++ W) * Gas.packet (Gas.attach π x (some a) U)))) := by
  intro ω P
  rw [mul_assoc,tiedFactor]
  simp only [P,add_mul,Finset.sum_mul,smul_mul_assoc,mul_add,Finset.mul_sum,mul_smul_comm,
    map_add,map_smul,map_sum,smul_eq_mul,eval_vertex,eval_attach _ _ _ _ _ _ _ none,mul_assoc]

end Tied

end Reduction

end Kondo
