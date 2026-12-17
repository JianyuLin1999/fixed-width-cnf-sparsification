import MarkedPrice

/-!
# The one-vertex case does not need to record a release set
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def scripts (H : Graph V) (Y : Finset V) (v : V) (j : ℕ) : Graph V :=
  if j = 1 then {∅} else probes H Y v j

def feeCount (r j : ℕ) : ℕ := if j = 1 then 1 else r.choose j

theorem scripts_card (hr : ∀ E ∈ H, E.card ≤ r) :
    (scripts H Y v j).card ≤ feeCount r j := by
  unfold scripts feeCount
  split
  · simp
  rw [probes,card_powersetCard]
  exact Nat.choose_le_choose _ (found_size hr _)

theorem Swap.script (hc : Swap H W X F C s k) (hl : k-s = 1 ∨ k-s ≤ s)
    (ha : A ⊆ H) (hx : Legal H X) (hf : F ∈ live A X) :
    ∃ v ∈ blocked H W (X ∪ C), ∃ P ∈ scripts H (X ∪ C) v (k-s),
    ∃ T ∈ (freed H W (X ∪ C) P).powerset,
      F ∈ (found A ((X ∪ C) ∪ insert v T)).powerset ∧
      X ⊆ (X ∪ C) \ P ∧ F.card = C.card + (T.card+1) := by
  by_cases h : k-s = 1
  · obtain ⟨v,hv⟩ := hc.left
    have h₁ := hc.less
    have h₂ := hc.room
    have h₃ := hc.small
    have h₄ : F.card = C.card + 1 := by
      have hu := card_pos.mpr hc.left
      rw [card_sdiff_of_subset hc.part] at hu
      omega
    have h₅ : insert v ∅ = F \ C := by
      have hu : (F \ C).card = 1 := by rw [card_sdiff_of_subset hc.part,h₄];omega
      exact eq_of_subset_of_card_le (insert_subset hv (empty_subset _)) (by simp [hu])
    refine ⟨v,hc.out hv,∅,by simp [scripts,h],∅,mem_powerset.mpr (empty_subset _),
      ?_,by simp [subset_union_left],by simpa using h₄⟩
    rw [h₅,union_assoc,union_sdiff_of_subset hc.part]
    exact mem_powerset.mpr (finds (fun E he => hx E (ha he)) hf)
  obtain ⟨v,hv,P,hp,ht⟩ := hc.report (hl.resolve_left h) ha hx hf
  exact ⟨v,hv,P,by simpa [scripts,h] using hp,ht⟩

def inputs (H : Graph V) (W : Finset V) : Graph V := W.powerset.filter (Legal H)

def signals (H A : Graph V) (W Y : Finset V) (j : ℕ) :=
  (blocked H W Y).sigma fun v => (scripts H Y v j).sigma fun P =>
    (freed H W Y P).powerset.sigma fun T => (found A (Y ∪ insert v T)).powerset

theorem send (ha : A ⊆ H) (hr : ranked A W k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ α) (hl : α ≤ 1) (hv : q ≤ p*α)
    (ha' : 0 ≤ a) (hs : k-s = 1 ∨ k-s ≤ s) :
    ∑ X ∈ inputs H W, tilt H W p a X * bill q (delayed H A X s) ≤
    ∑ Y ∈ inputs H W, ∑ z ∈ signals H A W Y (k-s),
      fare H W p a q α s Y z.2.1 z.2.2.1 := by
  simp only [bill_sum,mul_sum]
  rw [sum_sigma',sum_sigma']
  apply pay_by_decoding _ _ _ _ (fun z => ⟨z.1 \ z.2.2.2.2,z.2.2.2.2⟩)
  · exact fun _ _ => fare_nn hp hq hu
  intro z hz
  obtain ⟨X,F⟩ := z
  obtain ⟨hh,hf⟩ := mem_sigma.mp hz
  obtain ⟨hw,hx⟩ := mem_filter.mp hh
  obtain ⟨C,hc⟩ := exists_swap hx ha hr hf
  have hf' := (mem_filter.mp hf).1
  obtain ⟨v,hv',P,hp',T,ht,hm,hx',ht'⟩ := hc.script hs ha hx hf'
  refine ⟨⟨X ∪ C,v,P,T,F⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (mem_powerset.mp hw) (hc.part.trans (active_size hr hf').1)),hc.legal⟩,
    mem_sigma.mpr ⟨hv',mem_sigma.mpr ⟨hp',mem_sigma.mpr ⟨ht,hm⟩⟩⟩⟩,?_,
      hc.fee hp hq hu hl hv ha' hx' ht'⟩
  change (⟨(X ∪ C) \ F,F⟩ : (_ : Finset V) × Finset V) = ⟨X,F⟩
  rw [hc.restore]

end
end Flagship.Containers.Routing
