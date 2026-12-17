import PacketCertificate

/-!
# A deterministic proof of the sharp lower envelope
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

open Binary.Paper

theorem explicit_curve (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∃ K t : ℕ, 10 ≤ K ∧ 0 < t ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ N, MeshPoint K t N ((α/4)^2) x ε ∧ Certified K t N x α ε := by
  let δ := α/4
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := by unfold δ; linarith
  have hd2 : 0 < δ^2 := by positivity
  obtain ⟨K,hK⟩ := exists_nat_ge (max 10 (22/δ^2))
  obtain ⟨hk,hr⟩ := max_le_iff.mp hK
  have hk' : 10 ≤ K := by exact_mod_cast hk
  have hr' : 22 ≤ δ^2*(K+1:ℝ) := by linarith only [(div_le_iff₀ hd2).mp hr,hd2]
  obtain ⟨t,ht⟩ := exists_nat_ge (16/δ^2)
  have ht' : 0 < t := Nat.cast_pos.mp ((by positivity : 0 < 16/δ^2).trans_le ht)
  have h₁ : 16 ≤ δ^2*t := by linarith only [(div_le_iff₀ hd2).mp ht]
  refine ⟨K,t,hk',ht',?_⟩
  filter_upwards [available K t hx hd2 (by nlinarith)] with ε he
  obtain ⟨N,hw⟩ := he
  exact ⟨N,hw,hw.certified hk' ht' h₁ hr' hx hx' ha hu hd hd' (by unfold δ; linarith)⟩

theorem Certified.lower (hc : Certified K t N x α ε) (hn : 2 ≤ N) : Lower ε x α := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨γ,hg⟩ := generator p
  have h₃ : Fintype.card (Fin (N^(K+1))) ≤ Fintype.card (Point p K) := by
    rw [Fintype.card_fin,vec_card]
    exact Nat.pow_le_pow_left h₁.le _
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le h₃
  let f := (Fintype.equivFinOfCardEq (vec_card p (degreeCount K))).symm
  obtain ⟨hcurve,hbudget⟩ := hc p h₁ h₂ γ e f hg e.injective f.injective
  let Y := explicitAlphabet t γ e f
  exact ⟨N^(K+1),pow_pos (by omega : 0 < N) _,
    fun m => input m Y,fun m => law m Y (pow_pos hp.pos _),_,
    fun m => ⟨Real.exp_pos _,hcurve m⟩,hbudget⟩

/-- Same endpoint, with no random-alphabet existence theorem used. -/
theorem deterministic_lower (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Lower ε x α := by
  obtain ⟨K,t,_,_,he⟩ := explicit_curve hx hx' ha hu
  filter_upwards [he] with ε hε
  obtain ⟨_,hw,hc⟩ := hε
  exact hc.lower hw.base


end
end Flagship.Folded
