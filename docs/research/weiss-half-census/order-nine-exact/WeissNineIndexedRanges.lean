import WeissPackedTargets8
import WeissNineBatchCertificate

namespace WeissExecutableCount

def nineHasCertificate (mask : ℕ) : Prop :=
  ∃ weights inverse ties, checkNineBatchPacked mask weights inverse ties = true

def nineMaskRange (first last : ℕ) (masks : List ℕ) : Prop :=
  ∀ i, first ≤ i → i < last → ∀ mask, masks[i]? = some mask → nineHasCertificate mask

def nineRange (begin endIndex : ℕ) : Prop :=
  ∀ page, begin ≤ page → page < endIndex → ∀ masks, packed8[page]? = some masks →
    ∀ mask ∈ masks.toList, nineHasCertificate mask

theorem nineMaskRange_single (roster : List ℕ) (i mask : ℕ)
    (hAt : roster[i]? = some mask) (hMask : nineHasCertificate mask) :
    nineMaskRange i (i+1) roster := by
  intro j hLo hHi m hm
  have hEq : j = i := by omega
  subst j
  have hm' : m = mask := Option.some.inj (hm.symm.trans hAt)
  exact hm'.symm ▸ hMask

theorem nineMaskRange_join {a b c : ℕ} {roster : List ℕ}
    (left : nineMaskRange a b roster) (right : nineMaskRange b c roster) :
    nineMaskRange a c roster := by
  intro i hi hI mask hm
  by_cases hb : i < b
  · exact left i hi hb mask hm
  · exact right i (Nat.le_of_not_gt hb) hI mask hm

theorem nineRange_page (page : ℕ) (masks : Array ℕ) (last : ℕ)
    (hPage : packed8[page]? = some masks) (hSize : masks.toList.length = last)
    (hMasks : nineMaskRange 0 last masks.toList) : nineRange page (page+1) := by
  intro p hp hLast ms hms mask hm
  have hEq : p = page := by omega
  subst p
  have hArray : ms = masks := Option.some.inj (hms.symm.trans hPage)
  subst ms
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  exact hMasks i (Nat.zero_le _) (hSize ▸ hi) mask
    (by simpa only [List.getElem?_eq_getElem hi] using congrArg some he)

theorem nineRange_join {a b c : ℕ} (left : nineRange a b) (right : nineRange b c) :
    nineRange a c := by
  intro i hi hI masks hm mask hMask
  by_cases hb : i < b
  · exact left i hi hb masks hm mask hMask
  · exact right i (Nat.le_of_not_gt hb) hI masks hm mask hMask

theorem nineRange_collect (last : ℕ) (hLast : packed8.size = last)
    (hRoster : nineRange 0 last) :
    ∀ page ∈ packed8.toList, ∀ mask ∈ page.toList, nineHasCertificate mask := by
  intro page hp mask hm
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (by simpa using hp : page ∈ packed8)
  exact hRoster i (Nat.zero_le _) (hLast ▸ hi) page
    (by simpa only [Array.getElem?_eq_getElem hi] using congrArg some he) mask hm

end WeissExecutableCount
