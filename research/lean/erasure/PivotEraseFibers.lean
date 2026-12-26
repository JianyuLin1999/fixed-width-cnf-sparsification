import PivotEraseOutput

/-!
# Multiplicity at a fixed observed vertex
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem observed.unique (hd : (i,F,E) ∈ records W G k) (ho : observed G Y (i,F,E))
    (hd' : (i,F,U) ∈ records W G k) (ho' : observed G Y (i,F,U)) : E = U := by
  obtain ⟨_,_,he,_,hf,_⟩ := record_iff.mp hd
  obtain ⟨_,_,hu,_,hf',_⟩ := record_iff.mp hd'
  exact index_inj he hu (le_antisymm (ho.2.2 U hu hf' (ho'.rest hd'))
    (ho'.2.2 E he hf (ho.rest hd)))

def output (W : Finset V) (G : Graph V) (k : ℕ) (Y : Finset V) :=
  (records W G k).filter (observed G Y)

theorem output_mem {d : Record V} :
    d ∈ output W G k Y ↔ d ∈ records W G k ∧ observed G Y d := mem_filter

theorem output_fiber (ht : Frontier W K G k) (hk : IdealOn W K) (i : V) (Y : Finset V) :
    ((output W G k Y).filter (fun d => d.1 = i)).card ≤ 2^k := by
  let J := (output W G k Y).filter (fun d => d.1 = i)
  change J.card ≤ _
  by_cases hn : J.Nonempty
  · obtain ⟨⟨v,F,E⟩,hd⟩ := hn
    obtain ⟨hd₁,hv⟩ := mem_filter.mp hd
    have hv₁ : i = v := hv.symm
    subst i
    obtain ⟨hd₂,ho⟩ := output_mem.mp hd₁
    have he := (record_iff.mp hd₂).2.2.1
    have hc : E.powerset.card ≤ 2^k := by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) (ht.rank _ he).2.2
    refine le_trans (card_le_card_of_injOn (fun d : Record V => d.2.1) ?_ ?_) hc
    · rintro ⟨w,S,T⟩ h
      obtain ⟨h,hw⟩ := mem_filter.mp h
      obtain ⟨h₁,ho'⟩ := output_mem.mp h
      have hw' : w = v := hw
      subst w
      exact mem_powerset.mpr (ho'.subset h₁ he (ho.block ht hk hd₂).2)
    rintro ⟨w,S,T⟩ h ⟨w',S',T'⟩ h' e
    have hs : S = S' := e
    subst S'
    obtain ⟨h,hw⟩ := mem_filter.mp h
    obtain ⟨h',hw'⟩ := mem_filter.mp h'
    have hw'' : w' = w := hw'.trans hw.symm
    subst w'
    obtain ⟨hd,ho⟩ := output_mem.mp h
    obtain ⟨hd',ho'⟩ := output_mem.mp h'
    rw [ho.unique hd hd' ho']
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

end
end Flagship.Containers.Routing.Erasure
