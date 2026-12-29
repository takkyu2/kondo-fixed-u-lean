module

public import Kondo.InletTerm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

variable {κ : ℝ}

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U R : GridR m n} {V P Q : GridV m n}
  {D : Cube m → Cube m → ℝ}

open Kondo.Gas

variable {F f : Obs (MeshBox m n)} {σ : Spins (Prod.snd : MeshBox m n → Cube m)}
  {L : List (MeshBox m n)} {S : Finset (Cube m)} {φ : MeshBox m n → ℝ}
  {η b β : ℝ} {O : MeshBox m n → Dir → GridObs m n}
  {A : Bool → SpinState (MeshBox m n)} {ξ : Bool → MeshBox m n → ℝ}

variable {h : ℝ} {w : Cube m → ℝ}

set_option exponentiation.threshold 650

theorem grid_general (d : FixedRange g u) (hc : Curie.Accuracy g T κ) (z : Detailed E n dt T)
    (hL : Surface L) (hh : 0 < h) (hl : h ≤ 2^23*g*T) (i : Cube m)
    (hp : ∀ j, (∑ x ∈ slots Prod.snd j, |φ x|) ≤ 1/T*(h/2))
    (hsum : ∀ b, (∑ x ∈ slots Prod.snd i, contrastField (b/(h/2)) φ false x) = b*(1/T)*w i)
    (hF : F = Gas.history Prod.snd L (emptyPacket _))
    (hf : f = Gas.history Prod.snd L (Gas.probe i))
    (ha : gridValue E L dt T g u φ F ≠ 0) (hb : gridValue E L dt T g u 0 F ≠ 0) :
    |(gridValue E L dt T g u φ f / gridValue E L dt T g u φ F -
      gridValue E L dt T g u 0 f / gridValue E L dt T g u 0 F)/2 -
      h*w i/(4*T)| ≤ h/T*((h + κ*g^2)/T) := by
  subst F f
  obtain ⟨s,q,δ,V,R,hm,hs,hq,hT,ht₁,hs',hs₂,he⟩ := d.terminal hc.warm z
  have hv := hm.feed.1.1
  have hp₁ := spinScale_pos (q:=q) hv.scale
  have hg := d.pos
  have ht := z.temp
  have hF := standard_good Prod.snd hL
  have h₀ := standard_one Prod.snd L
  obtain ⟨A,c,O,k,cost,resp,h₁,hu,hc',hw'⟩ :=
    hm.comparison z hg hq hT hL
      (tilt_price hg hp₁ ht ht₁) (by positivity) (tilt_small hg ht hs hl) (fun j => by
        rw [← Finset.sum_mul,mesh_slot_time z j];exact hp j) hF h₀ ha hb
  have H : Control A (spins Prod.snd hL) O (contrastField (spinScale q s*T/64/(h/2)) φ) c dt (1/T) g (spinScale q s*T/64) q s := ⟨k,cost,resp,hu,hc'⟩
  have h₂ := H.estimate (hp i) hF h₀ h₁ (probe_good _ hL i) (Hub.probe_charged _ hL i)
    (fun _ hx => probe_unit hL hx)
  rw [hw',hsum] at h₂
  exact tilt_cancel hp₁ ht hh (h₂.trans (mul_le_mul_of_nonneg_left
    (tilt_loss hc hg hv.scale hv.unit ht hv.account hs' hs₂ he h) (by positivity)))

theorem grid (d : FixedRange g u) (hc : Curie.Accuracy g T κ) (z : Detailed E n dt T)
    (hL : Surface L) (hw : ∀ i, |w i| ≤ 1) (hh : 0 < h) (hl : h ≤ 2^23*g*T) (i : Cube m)
    (hφ : φ = fieldAmp Prod.snd w h dt)
    (hF : F = Gas.history Prod.snd L (emptyPacket _))
    (hf : f = Gas.history Prod.snd L (Gas.probe i))
    (ha : gridValue E L dt T g u φ F ≠ 0) (hb : gridValue E L dt T g u 0 F ≠ 0) :
    |(gridValue E L dt T g u φ f / gridValue E L dt T g u φ F -
      gridValue E L dt T g u 0 f / gridValue E L dt T g u 0 F)/2 -
      h*w i/(4*T)| ≤ h/T*((h + κ*g^2)/T) := by
  subst φ
  refine grid_general d hc z hL hh hl i ?_ (field_sum _ _ _ (mesh_slot_time z i) hh) hF hf ha hb
  intro j
  rw [← mesh_slot_time z j,Finset.sum_mul]
  exact sum_le_sum fun _ _ => field_sharp _ hw hh z.step _

end Curie

end Reduction

end Kondo
