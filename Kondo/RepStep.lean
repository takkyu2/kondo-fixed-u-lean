module

public import Kondo.RepSlope
public import Kondo.RepCurve

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Kondo.Path Thermo

/-- Hypotheses for comparing the two endpoints of the spin interpolation.
Only the indicated one-parameter family of extra spin interactions is used. -/
structure Comparison (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u T ℓ : ℝ) : Prop extends WeakBox J g ℓ where
  order : Function.Injective o
  symm : ∀ i j, J i j = J j i
  bip : bipartite J η
  u0 : 0 ≤ u
  temp : 0 < T
  slope : ∀ R, (∀ i, incidence R η i ≤ 100) → ∀ s ∈ Set.Icc 0 g,
    let K := freeK J (g/20)
    let ω := gibbs (curve o J K R η g u s) T false
    |ω (total V exchange) - 2*s*ω (rkky K η)| ≤ 3*((Fintype.card V:ℝ)*(4/10^18*g))

theorem Region.comparison (h : Region J g u ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) : Comparison o J η g u T ℓ := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  refine ⟨h.toWeakBox,ho,hj,hp,h.u0,ht,?_⟩
  intro R hr s hs
  dsimp only
  rw [curve_eq]
  exact h.slope hE ho hj hp hs ht htg (Interpolate.auxiliary h.toWeakBox o hj hp hs hr)

theorem Comparison.difference (h : Comparison o J η g u T ℓ)
    (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    |free (curve o J K R η g u g) T - free (curve o J K R η g u 0) T| ≤
      12/10^18*(Fintype.card V:ℝ)*g^2 := by
  let c := 3*((Fintype.card V:ℝ)*(4/10^18*g))
  refine le_trans (Interpolate.vary (P := fun s => s*c) h.pos h.temp (continuous_id.mul continuous_const)
    (curve_trans h.symm o (freeK J (g/20)) R η g u) ?_) (by dsimp [c]; ring_nf; exact le_rfl)
  intro s hs
  refine ⟨c,by simpa using (hasDerivAt_id' s).mul_const c,?_⟩
  exact h.slope R hr s hs

theorem Region.difference (h : Region J g u ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    |free (curve o J K R η g u g) T - free (curve o J K R η g u 0) T| ≤
      12/10^18*(Fintype.card V:ℝ)*g^2 :=
  (h.comparison ho hj hp ht htg).difference hr

end Rep

end Kondo
