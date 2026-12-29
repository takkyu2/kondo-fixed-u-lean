module

public import Kondo.KuboPortion
public import Kondo.KuboStrong

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

variable {A X : Op V} {d : ℝ}

theorem segment (ha : Aᵀ = A) (hy : Xᵀ = X)
    (hp : totalQ V*A = A*totalQ V) (hx : totalQ V*X = X*totalQ V)
    (hz : 0 < partitionQ A T c) (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    let ω := gibbs A T c
    2*d*ω (X*X)-d^2/2*(ω (comm X (comm A X))/T) ≤ dynamical A X T c := by
  have he := div_le_div_of_nonneg_right (sector ha (select_t c) (select_comm hp c) (select_sq c)
    (select_comm hx c) hy T hd) hz.le
  rw [sub_div,mul_div_assoc,mul_div_assoc (d^2/2),div_right_comm _ T (partitionQ A T c)] at he
  exact he

theorem exact_rate [dv : DecidableEq V] (ha : Aᵀ = A) (hy : Xᵀ = X) (ht : 0 < T)
    (hp : totalQ V*A = A*totalQ V) (hx : totalQ V*X = X*totalQ V)
    (hz : 0 < partitionQ A T c) (hm : gibbs A T c X = 0) :
    let ω := gibbs A T c
    let z := dirichlet A ω X
    let b := ω (X*X)
    let y := T * deriv (field A X T c) 0
    b-y ∈ Set.Icc (0:ℝ) (z/(6*T)) ∧
      ∀ d ∈ Set.Icc (0:ℝ) (1/2), 2*d*b-d^2*z/T ≤ y := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  intro ω z b y
  have he : y = dynamical A X T c := by
    unfold y
    rw [(origin ht hp hx hz hm).deriv,mul_div_cancel₀ _ ht.ne']
  rw [he]
  obtain ⟨_,hb,hc⟩ := differ ha hy hp hx hz
  refine ⟨⟨sub_nonneg.mpr hb,hc.trans_eq ?_⟩,fun d hd => le_of_eq_of_le ?_
    (segment ha hy hp hx hz hd)⟩
  · simp only [z,dirichlet,Nat.cast_ofNat,ω]
    field_simp
    ring
  simp only [z,dirichlet,Nat.cast_ofNat,ω,b]
  ring

end Kubo

end Kondo
