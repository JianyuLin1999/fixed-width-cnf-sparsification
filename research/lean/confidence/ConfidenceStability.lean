import ConfidenceSlack
import ConfidenceExceptional

/-!
# Near-maximal avoidance and a common set of singleton tests
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}
variable {γ ρ θ ξ : ℝ}

theorem stable_sites (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (ht : 0 ≤ t) (hb : 1 ≤ b) (hp : Envelope W w k t b x)
    (hg : Covers G H) (ho : Costly H (fun v => b*w v) (Fragments.price (fun v => b*w v) G))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hx : t*(1+γ) ≤ x*b^2) (hy : t*T+δ < x)
    (hne : Real.exp (-(t*T+δ)) + Real.exp (-x) ≤ survive H W w t) :
    let S := sites G W
    t*Fragments.price w (G \ singles S) ≤ δ/γ ∧
    |t*((∑ v ∈ S, w v)-T)| ≤ δ/γ ∧
    mean W w t (uses_site H S) ≤ Real.exp (-x) ∧
    mean W w t (mistake H S) ≤
      Real.exp (-(t*T))*(Real.exp (δ/γ)-Real.exp (-δ)) + Real.exp (-x) := by
  let S := sites G W
  let s := ∑ v ∈ S, w v
  let a := Fragments.price w (G \ singles S)
  have hh : T ≤ s+a := by
    have he := sum_sdiff (sites_sub G W) (f:=fun E => ∏ v ∈ E, w v)
    have hu := hc _ (to_hits hg)
    unfold s a S
    rw [←sites_price]
    unfold Fragments.price at *
    linarith
  have hs : 0 ≤ s := sum_nonneg fun v _ => (hw v).le
  have ha : 0 ≤ a := nn hw _
  have hm := marked hr hw ht hb hp hg ho
  obtain ⟨h₁,h₂⟩ := locate ht hs ha hγ hγ' hx hh hy
    (hne.trans (split_bound hr hw ht hb hp hg ho s rfl a rfl))
  refine ⟨h₁,h₂,hm,?_⟩
  rw [error_identity (sites_in G W)]
  exact control_error h₂ hne hm

theorem stability (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hh : k ≤ 2^h) (ht : 0 ≤ t) (hb : 1 ≤ b)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hx : t*(1+γ) ≤ x*b^2)
    (hx' : x ≤ t/b - 2*excess h 1 t) (hy : t*T+δ < x)
    (hne : Real.exp (-(t*T+δ)) + Real.exp (-x) ≤ survive H W w t) :
    ∃ (S : Finset V) (A : Graph V), S ⊆ W ∧ Hits A (outside H S) ∧
      t*Fragments.price w A ≤ δ/γ ∧
      |t*((∑ v ∈ S, w v)-T)| ≤ δ/γ ∧
      mean W w t (uses_site H S) ≤ Real.exp (-x) ∧
      mean W w t (mistake H S) ≤
        Real.exp (-(t*T))*(Real.exp (δ/γ)-Real.exp (-δ)) + Real.exp (-x) := by
  obtain ⟨G,hg,ho⟩ := optimum hr.base (fun v => mul_pos (show 0 < b by linarith) (hw v))
  exact ⟨_,_,sites_in G W,large_hits hg W,stable_sites hr hw hc ht hb (promise hw hh ht hb hx')
    hg ho hγ hγ' hx hy hne⟩

end
end Flagship.Containers.Routing.Precision
