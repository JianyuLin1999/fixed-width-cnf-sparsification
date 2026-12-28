import SeventeenEightFrame

/-!
# Every realized half of the eight labels carries mass above 1/2
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}

theorem Octet.four_mass (a : Octet W w f T Q) (hp : RowAt f Q P) (he : P.card = 4) :
    1/2 < mass w ((living W f Q).filter fun v => omissions f Q v = P) := by
  have hb := a.other_half hp he
  have hc : (Q \ P).card = 4 := by rw [card_sdiff_of_subset hp.sub.1,a.size,he]
  let U := pool W f Q (Q \ P)
  have h : (P.card:ℝ) ≤ 2 * mass w U + 2 * mass w (U.filter fun v => omissions f Q v = P) := by
    refine (a.fam.count hb hp.sub.1 disjoint_sdiff_self_left).trans ?_
    rw [mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    next hv' =>
      rw [hv',inter_self,he]
      push_cast
      linarith
    next hv' =>
      have h₂ : ((P ∩ omissions f Q v).card:ℝ) ≤ 2 := by
        exact_mod_cast a.two_inter hp he (hb.neighbor hv).1 (Ne.symm hv')
      linarith only [mul_le_mul_of_nonneg_left h₂ (a.fam.pos v)]
  have h₁ : mass w U < 3/2 := a.cheap hb (by omega)
  have h₂ := a.fam.mono (show U.filter (fun v => omissions f Q v = P) ⊆
      (living W f Q).filter (fun v => omissions f Q v = P) from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,(hb.neighbor hv).1⟩,hv'⟩)
  rw [he] at h
  push_cast at h
  linarith only [h,h₁,h₂]

theorem Octet.exists_four (a : Octet W w f T Q) :
    ∃ P, RowAt f Q P ∧ P.card = 4 := by
  by_contra! hn
  have hs (R) (hr : RowAt f Q R) : R.card ≤ 2 := by
    have := a.no_three hr
    have := a.small R hr
    have := hn R hr
    omega
  obtain ⟨P,hp⟩ := a.fam.exists_row (show 1 < Q.card by rw [a.size]; decide)
  have h₁ := a.fam.cover hp (b:=2) fun R hr _ => by exact_mod_cast hs R hr
  rw [a.size] at h₁
  push_cast at h₁
  have h₂ := left_drop (W:=W) (w:=w) (T:=T) hp (le_refl _)
  have h₃ : (P.card:ℝ) ≤ 2 := by exact_mod_cast hs P hp
  have h₄ : left W w f T P ≤ 1 := by linarith only [h₁,h₂,h₃,a.low]
  have h₅ : (P.card:ℝ) ≤ 1 := by exact_mod_cast a.fam.cut_base (a.sep.sub hp.sub.1) h₄
  linarith only [a.low,h₁,h₂,h₅,a.fam.remaining hp.ne]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
