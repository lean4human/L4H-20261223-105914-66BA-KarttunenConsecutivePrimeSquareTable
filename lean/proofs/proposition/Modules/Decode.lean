import Rows0
import Rows1
import Rows2
import Rows3
import Rows4
namespace KTable
theorem succRow {p : ℕ → Prop} {n : ℕ} (a : p n) (b : ∀ j, j < n → p j) :
    ∀ j, j < n+1 → p j := by
  intro j h
  rcases (Nat.le_of_lt_succ h).eq_or_lt with e|e
  · exact e.symm ▸ a
  exact b j e

theorem test : ∀ i, i < 10000 → agrees i = true := by
  apply fromRows
  apply succRow row99
  apply succRow row98
  apply succRow row97
  apply succRow row96
  apply succRow row95
  apply succRow row94
  apply succRow row93
  apply succRow row92
  apply succRow row91
  apply succRow row90
  apply succRow row89
  apply succRow row88
  apply succRow row87
  apply succRow row86
  apply succRow row85
  apply succRow row84
  apply succRow row83
  apply succRow row82
  apply succRow row81
  apply succRow row80
  apply succRow row79
  apply succRow row78
  apply succRow row77
  apply succRow row76
  apply succRow row75
  apply succRow row74
  apply succRow row73
  apply succRow row72
  apply succRow row71
  apply succRow row70
  apply succRow row69
  apply succRow row68
  apply succRow row67
  apply succRow row66
  apply succRow row65
  apply succRow row64
  apply succRow row63
  apply succRow row62
  apply succRow row61
  apply succRow row60
  apply succRow row59
  apply succRow row58
  apply succRow row57
  apply succRow row56
  apply succRow row55
  apply succRow row54
  apply succRow row53
  apply succRow row52
  apply succRow row51
  apply succRow row50
  apply succRow row49
  apply succRow row48
  apply succRow row47
  apply succRow row46
  apply succRow row45
  apply succRow row44
  apply succRow row43
  apply succRow row42
  apply succRow row41
  apply succRow row40
  apply succRow row39
  apply succRow row38
  apply succRow row37
  apply succRow row36
  apply succRow row35
  apply succRow row34
  apply succRow row33
  apply succRow row32
  apply succRow row31
  apply succRow row30
  apply succRow row29
  apply succRow row28
  apply succRow row27
  apply succRow row26
  apply succRow row25
  apply succRow row24
  apply succRow row23
  apply succRow row22
  apply succRow row21
  apply succRow row20
  apply succRow row19
  apply succRow row18
  apply succRow row17
  apply succRow row16
  apply succRow row15
  apply succRow row14
  apply succRow row13
  apply succRow row12
  apply succRow row11
  apply succRow row10
  apply succRow row9
  apply succRow row8
  apply succRow row7
  apply succRow row6
  apply succRow row5
  apply succRow row4
  apply succRow row3
  apply succRow row2
  apply succRow row1
  apply succRow row0
  intro j h
  omega
end KTable
