import HeavyNestLaw

/-!
# The price and probability inequalities for arbitrary light rank
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}
variable {m d : ℕ}

theorem nested_bound (ht : 0 < t) (hT : 0 < T) (hu : T ≤ 1) (hd : 1 ≤ d)
    (hH : ranked H (B ∪ A) (k+d)) (hw : ∀ v, 0 < w v)
    (hh : ∀ v ∈ A, 1 ≤ w v) (hl : ∀ E ∈ H, (E ∩ B).card ≤ d)
    (hc : Costly H w T) (strict : Bool) :
    trial H A B w t t ∅ ≤ blend t k (worst d T t strict) := by
  let m := B.sup id + 1
  have hb : Disjoint B (row m d) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h : i ≤ B.sup id := le_sup (f:=id) hi
    have h' := (mem_Ico.mp hj).1
    unfold m at h'
    omega
  let u (i) := if i ∈ B then w i else 1
  have hp (i) : 0 < u i := by unfold u; split; exact hw i; exact one_pos
  have he (i) (hi : i ∈ B) : u i = w i := if_pos hi
  have hf (i) (hi : i ∈ row m d) : u i = 1 := if_neg (disjoint_right.mp hb hi)
  have hr := nested_rank hd hl hb
  have hg := nested_price hu hp hb he hf hc hr.base
  have h₁ := embed_all (fun v => (hp v).le) hr hg ht hT strict
  rw [survive,Profile.blocks hb] at h₁
  let f (S : Finset ℕ) := mean (row m d) u t (fun X => okay (nested H B m d) (S ∪ X))
  have heq : mean B u t f = mean B w t f := by
    rw [mean,mean,sum_congr (s₁:=B) rfl he]
    congr 1
    refine sum_congr rfl fun X hx => ?_
    have h : Profile.line u t X = Profile.line w t X := by
      refine prod_congr rfl fun v hv => ?_
      rw [he v (mem_powerset.mp hx hv)]
    rw [h]
  have he' : mean B w t (fun Y => miss t k*1+(1-miss t k)*f Y) =
      blend t k (mean B u t f) := by rw [Profile.linear,fixed,mul_one,blend,heq]
  refine le_trans ?_ (blend_mono ht.le k h₁)
  change trial H A B w t t ∅ ≤ blend t k (mean B u t f)
  rw [←he']
  simp only [trial,union_empty,mul_one]
  exact Profile.monotone ht.le (fun v _ => (hw v).le) fun _ hs =>
    nested_cond ht.le hw hp hH hh hb hf hs

theorem light_bound (ht : 0 < t) (hT : 0 < T) (hu : T ≤ 1) (hd : 1 ≤ d)
    (hH : ranked H W (k+d)) (hw : ∀ v, 0 < w v)
    (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ d)
    (hc : Costly H w T) (strict : Bool) :
    survive H W w t ≤ blend t k (worst d T t strict) := by
  let B := W.filter (fun v => w v < 1)
  have hB : B ⊆ W := filter_subset _ _
  have ha : Disjoint B (W \ B) := disjoint_sdiff_self_right
  have he := union_sdiff_of_subset hB
  have hh : ∀ v ∈ W \ B, 1 ≤ w v := by
    intro v hv
    obtain ⟨hW,hn⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hW,h⟩)
  have hl' : ∀ E ∈ H, (E ∩ B).card ≤ d := by
    intro E hE
    refine le_trans (card_le_card ?_) (hl E hE)
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨h₁,(mem_filter.mp h₂).2⟩
  have h := nested_bound ht hT hu hd (k:=k) (H:=H) (B:=B) (by rwa [he]) hw hh hl' hc strict
  rwa [trial_same ha,he] at h

end
end Flagship.Containers.Routing.Precision.Heavy
