import SpectrumCount
import SpectrumProduct

/-!
# The spectrum is constant on a short right interval at every price
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem near_pack (hr : 1 ≤ r) (hT : 0 ≤ T) (hx : T ≤ x) (hu : x ≤ T+δ)
    (hn : n+1 ≤ index r x) (hd : δ ≤ 1) :
    ∃ u, Relaxed r T δ (n+1) u := by
  obtain ⟨W,H,w,f,hw,hH,hc,hi,hp⟩ :=
    one_system ((criterion hr (hT.trans hx)).mp hn)
  have hc' : Costly H w T := fun G hg => hx.trans (hc G hg)
  refine approximate hw hH hc' hT hd ⟨f,?_,?_⟩
  · intro i
    obtain ⟨ha,hb,_,G,hg,hu'⟩ := (hp i).near
    exact ⟨ha,by linarith,by linarith [(hp i).2.1],G,hg,by linarith⟩
  exact fun i j hij => le_trans (by norm_num : (1:ℝ)/4 ≤ 1)
    ((hp i).distance (hp j) hc hw (hi.ne hij))

theorem right_interval (hr : 1 ≤ r) (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, T ≤ x → x ≤ T+δ → index r x = index r T := by
  obtain ⟨δ,hd,hd',hn⟩ := gap r _ T (maximal r hT)
  refine ⟨δ,hd,?_⟩
  intro x hx hu
  refine le_antisymm ?_ (index_mono hr hT hx)
  by_contra! hh
  obtain ⟨u,h⟩ := near_pack hr hT hx hu hh (by linarith)
  exact hn u h

def threshold (r n : ℕ) := sInf {T | 0 ≤ T ∧ n ≤ index r T}

theorem threshold_iff (hr : 2 ≤ r) (hT : 0 ≤ T) (n : ℕ) :
    threshold r n ≤ T ↔ n ≤ index r T := by
  let S : Set ℝ := {x | 0 ≤ x ∧ n ≤ index r x}
  have hb : BddBelow S := ⟨0,fun _ hx => hx.1⟩
  have hr' : 1 ≤ r := by omega
  constructor
  · intro h
    have h₁ : n ≤ index r n :=
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr n)).trans
        (powers hr' le_rfl)
    have h₂ : S.Nonempty := ⟨n,Nat.cast_nonneg _,h₁⟩
    obtain ⟨δ,hd,hh⟩ := right_interval hr' hT
    have h₃ : sInf S < T+δ := h.trans_lt (lt_add_of_pos_right _ hd)
    obtain ⟨x,hx,hu⟩ := exists_lt_of_csInf_lt h₂ h₃
    rw [←hh (T+δ) (by linarith) le_rfl]
    exact hx.2.trans (index_mono hr' hx.1 hu.le)
  intro hn
  exact csInf_le hb ⟨hT,hn⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
