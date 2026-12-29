module

public import Kondo.SurgeWitness

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

structure Profile (L : Levels A) (o : V → ℕ) (D : Op V) : Prop where
  symm : Dᵀ = D
  fast : Fast L o 1 D 32
  leg : ∀ i, Commute D (Lieb.leg o i)ᵀ
  select : Commute D (selectQ V true)

def density (f : V → ℝ) := (∑ i, |f i|)⁻¹ • M f

theorem local_spin (ho : Function.Injective o) (i : V) :
    Lieb.Local o 1 (atSite i locZ) :=
  ins (by simp) (Confined.put (o := o) (even_graded z_even) (mem_singleton_self i))
    (Inside.site ho z_even (mem_singleton_self i))
    ((cap_z i).mono (by norm_num))

variable (L : Levels (H o J g u))

theorem fast_spin (h : Grid o J g u) (f : V → ℝ) (t : ℝ) :
    Both L t 1 (M f) o ((∑ i, |f i|) * (32 * Real.exp (1024* |t|))) := by
  let r := 32 * Real.exp (1024* |t|)
  have hi (i : V) : Both L t 1 (f i • atSite i locZ) o (|f i| * r) := by
    have hm := (fast_local L h (local_spin h.inj i)).2 t
    unfold Both
    rw [map_smul,map_smul]
    exact ⟨hm.1.scale _,hm.2.scale _⟩
  unfold Both
  rw [M,map_sum,map_sum]
  have he : ∑ i, |f i| * r = (∑ i, |f i|)*r := (Finset.sum_mul ..).symm
  exact ⟨(Ripple.sum _ fun i _ => (hi i).1).mono he.le,
    (Ripple.sum _ fun i _ => (hi i).2).mono he.le⟩

theorem profile (h : Grid o J g u) {f : V → ℝ} (hf : 0 < ∑ i, |f i|) :
    Profile L o (density f) := by
  refine ⟨by simp [density],⟨by norm_num,fun t => ?_⟩,?_,?_⟩
  · have hh := fast_spin L h f t
    have he : ∀ z : ℝ, |(∑ i, |f i|)⁻¹| * ((∑ i, |f i|) * z) = z := by
      intro z
      rw [abs_of_pos (inv_pos.mpr hf),inv_mul_cancel_left₀ hf.ne']
    unfold Both
    rw [density,map_smul,map_smul]
    exact ⟨(hh.1.scale _).mono (he _).le,(hh.2.scale _).mono (he _).le⟩
  · intro i
    apply Commute.smul_left
    show _ * _ = _ * _
    simp only [M,Lieb.leg,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,z_ct]
  exact (show Commute (M f) (selectQ V true) from
    (select_comm (M_Q f) true).symm).smul_left _

end Surge

end Kondo
