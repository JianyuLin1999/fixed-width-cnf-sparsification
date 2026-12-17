import PinProject

/-!
# Tickets for compatible tests with prescribed labels
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

def readings (o : Fin m) (Z : Finset (Fin n)) (e : Fin n → Fin m) (C : Host n) (J : Host m) :=
  traces o (vertices C) (univ.filter (Match C J Z e))

def order (o : Fin m) (Z : Finset (Fin n)) (e : Fin n → Fin m) (ν : Fin m → Fin r)
    (J : Host m) (C : Host n) : Finset (Ticket n r) :=
  (readings o Z e C J).image (fun f => (loose C Z, ν ∘ f))

theorem order_cost (o : Fin m) (ν : Fin m → Fin r) (e : Fin n → Fin m) (Z : Finset (Fin n))
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (hn : C.Nonempty) (hc : C ⊆ pairs n)
    (P : Ticket n r → Prop) : bill P (order o Z e ν J C) ≤ charge m r Δ Z C := by
  let I := order o Z e ν J C
  have hx (i) (hi : i ∈ I.filter P) : fee r i.1.card = fee r (loose C Z).card := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    rfl
  have hy : (readings o Z e C J).card ≤ countCap m Δ (freeParts C Z) (vertices C).card :=
    (budget hn hc Z).maps o e hj hd (fun _ hf => (mem_filter.mp hf).2.edges)
      (fun _ hf => (mem_filter.mp hf).2.ext)
  rw [bill,←sum_filter,sum_congr rfl hx,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_filter_le ..).trans (card_image_le.trans hy))) (by unfold fee;positivity)

theorem order_present (h : Frame Z e ν ι) (o : Fin m)
    (hm : Match C J Z e (complete Z e ι π)) :
    ∃ i ∈ order o Z e ν J C, fixedAt i.1 i.2 π := by
  let f := complete Z e ι π
  have ht : cutMap o (vertices C) f ∈ readings o Z e C J :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hm⟩)
  refine ⟨_,mem_image_of_mem (fun g => (loose C Z,ν ∘ g)) ht,?_⟩
  intro v hv
  obtain ⟨hv,hz⟩ := mem_sdiff.mp hv
  change π v = ν (cutMap o (vertices C) f v)
  rw [cut_at hv]
  simp only [f,complete,if_neg hz]
  exact (h.cancel _).symm

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
