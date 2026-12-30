import WeissSevenCoverage
import WeissSevenFastWitness
import WeissSevenBoundaryData0
import WeissSevenBoundaryData1
import WeissSevenBoundaryData2
import WeissSevenBoundaryData3
import WeissSevenBoundaryData4
import WeissSevenBoundaryData5
import WeissSevenBoundaryData6
import WeissSevenBoundaryData7

open scoped Sym2

namespace WeissExecutableCount

private def row0 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row1 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row2 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row3 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row4 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row5 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row6 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row7 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row8 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row9 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row10 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row11 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row12 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row13 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row14 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row15 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row16 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row17 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row18 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row19 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row20 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row21 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row22 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row23 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row24 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row25 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row26 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row27 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row28 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row29 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row30 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row31 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row32 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row33 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row34 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row35 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row36 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row37 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row38 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row39 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row40 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row41 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row42 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row43 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row44 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row45 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row46 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row47 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row48 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row49 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row50 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row51 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row52 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row53 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row54 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row55 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row56 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row57 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row58 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row59 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row60 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row61 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row62 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row63 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row64 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row65 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row66 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row67 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row68 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row69 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row70 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row71 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row72 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row73 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row74 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row75 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row76 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row77 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row78 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row79 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row80 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row81 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row82 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row83 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row84 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row85 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row86 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row87 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row88 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row89 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row90 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row91 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row92 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row93 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row94 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row95 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row96 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row97 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row98 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row99 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row100 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row101 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row102 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row103 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row104 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row105 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row106 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row107 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row108 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row109 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row110 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row111 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row112 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row113 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row114 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row115 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row116 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row117 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row118 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row119 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row120 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row121 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row122 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row123 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row124 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row125 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row126 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row127 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row128 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row129 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row130 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row131 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row132 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row133 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row134 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row135 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row136 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row137 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row138 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row139 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row140 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row141 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row142 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row143 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row144 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row145 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row146 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row147 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row148 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row149 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row150 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row151 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row152 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row153 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row154 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row155 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row156 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row157 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row158 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row159 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row160 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row161 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row162 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row163 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row164 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row165 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row166 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row167 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row168 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row169 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row170 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row171 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row172 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row173 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row174 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row175 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row176 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row177 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row178 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row179 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row180 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row181 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row182 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row183 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row184 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row185 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row186 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row187 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row188 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row189 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row190 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row191 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row192 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row193 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row194 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row195 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row196 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row197 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row198 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row199 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row200 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row201 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row202 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row203 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row204 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row205 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row206 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row207 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row208 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row209 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row210 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row211 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row212 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row213 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row214 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row215 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row216 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row217 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row218 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row219 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row220 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row221 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row222 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row223 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row224 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row225 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row226 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row227 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row228 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row229 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row230 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row231 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row232 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row233 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row234 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row235 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row236 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row237 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row238 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row239 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row240 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row241 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row242 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row243 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row244 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row245 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row246 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row247 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row248 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row249 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row250 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row251 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row252 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row253 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row254 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row255 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row256 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row257 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row258 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row259 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row260 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row261 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row262 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row263 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row264 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row265 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row266 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row267 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row268 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row269 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row270 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row271 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row272 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row273 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row274 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row275 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row276 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row277 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row278 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row279 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row280 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row281 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row282 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row283 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row284 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row285 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row286 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row287 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row288 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row289 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row290 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row291 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row292 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row293 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row294 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row295 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row296 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row297 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row298 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row299 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row300 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row301 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row302 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row303 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row304 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row305 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row306 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row307 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row308 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row309 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row310 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row311 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row312 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row313 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row314 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row315 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row316 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row317 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row318 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row319 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row320 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row321 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row322 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row323 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row324 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row325 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row326 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row327 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row328 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row329 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row330 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row331 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row332 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row333 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row334 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row335 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row336 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row337 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row338 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row339 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row340 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row341 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row342 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row343 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row344 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row345 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row346 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row347 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row348 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row349 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row350 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row351 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row352 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row353 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row354 : ClassificationRow := .excluded ⟨boundary0, [0,1,2,3,4,5,6]⟩
private def row355 : ClassificationRow := .excluded ⟨boundary1, [0,1,2,3,4,5,6]⟩
private def row356 : ClassificationRow := .excluded ⟨boundary1, [0,1,2,3,4,5,6]⟩
private def row357 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row358 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row359 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row360 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row361 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row362 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row363 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row364 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row365 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row366 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row367 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row368 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row369 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row370 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row371 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row372 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row373 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row374 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row375 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row376 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row377 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row378 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row379 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row380 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row381 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row382 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row383 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row384 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row385 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row386 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row387 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row388 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row389 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row390 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row391 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row392 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row393 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row394 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row395 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row396 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row397 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row398 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row399 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row400 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row401 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row402 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row403 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row404 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row405 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row406 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row407 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row408 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row409 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row410 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row411 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row412 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row413 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row414 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row415 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row416 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row417 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row418 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row419 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row420 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row421 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row422 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row423 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row424 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row425 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row426 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row427 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row428 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row429 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row430 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row431 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row432 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row433 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row434 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row435 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row436 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row437 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row438 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row439 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row440 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row441 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row442 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row443 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row444 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row445 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row446 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row447 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row448 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row449 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row450 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row451 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row452 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row453 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row454 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row455 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row456 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row457 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row458 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row459 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row460 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row461 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row462 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row463 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row464 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row465 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row466 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row467 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row468 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row469 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row470 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row471 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row472 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row473 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row474 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row475 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row476 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row477 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row478 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row479 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row480 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row481 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row482 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row483 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row484 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row485 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row486 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row487 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row488 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row489 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row490 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row491 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row492 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row493 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row494 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row495 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row496 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row497 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row498 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row499 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row500 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row501 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row502 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row503 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row504 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row505 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row506 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row507 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row508 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row509 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row510 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row511 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row512 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row513 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row514 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row515 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row516 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row517 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row518 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row519 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row520 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row521 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row522 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row523 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row524 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row525 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row526 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row527 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row528 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row529 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row530 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row531 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row532 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row533 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row534 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row535 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row536 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row537 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row538 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row539 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row540 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row541 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row542 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row543 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row544 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row545 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row546 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row547 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row548 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row549 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row550 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row551 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row552 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row553 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row554 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row555 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row556 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row557 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row558 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row559 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row560 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row561 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row562 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row563 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row564 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row565 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row566 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row567 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row568 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row569 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row570 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row571 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row572 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row573 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row574 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row575 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row576 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row577 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row578 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row579 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row580 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row581 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row582 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row583 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row584 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row585 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row586 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row587 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row588 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row589 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row590 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row591 : ClassificationRow := .excluded ⟨boundary3, [0,1,2,3,4,5,6]⟩
private def row592 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row593 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row594 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row595 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row596 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row597 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row598 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row599 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row600 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row601 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row602 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row603 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row604 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row605 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row606 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row607 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row608 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row609 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row610 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row611 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row612 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row613 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row614 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row615 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row616 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row617 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row618 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row619 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row620 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row621 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row622 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row623 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row624 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row625 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row626 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row627 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row628 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row629 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row630 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row631 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row632 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row633 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row634 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row635 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row636 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row637 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row638 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row639 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row640 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row641 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row642 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row643 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row644 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row645 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row646 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row647 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row648 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row649 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row650 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row651 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row652 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row653 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row654 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row655 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row656 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row657 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row658 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row659 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row660 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row661 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row662 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row663 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row664 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row665 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row666 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row667 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row668 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row669 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row670 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row671 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row672 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row673 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row674 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row675 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row676 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row677 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row678 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row679 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row680 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row681 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row682 : ClassificationRow := .excluded ⟨boundary4, [0,1,2,3,4,5,6]⟩
private def row683 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,6,5]⟩
private def row684 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row685 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row686 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row687 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,6,4,5]⟩
private def row688 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row689 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row690 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row691 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row692 : ClassificationRow := .excluded ⟨boundary8, [0,1,2,3,4,5,6]⟩
private def row693 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row694 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row695 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,6,5]⟩
private def row696 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row697 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row698 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row699 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row700 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row701 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row702 : ClassificationRow := .excluded ⟨boundary7, [0,1,2,3,4,5,6]⟩
private def row703 : ClassificationRow := .excluded ⟨boundary7, [0,1,2,3,4,5,6]⟩
private def row704 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,6,5]⟩
private def row705 : ClassificationRow := .excluded ⟨boundary7, [0,1,2,3,4,5,6]⟩
private def row706 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,6,5]⟩
private def row707 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row708 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row709 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row710 : ClassificationRow := .excluded ⟨boundary8, [0,1,2,3,4,5,6]⟩
private def row711 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row712 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row713 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row714 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row715 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row716 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row717 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row718 : ClassificationRow := .excluded ⟨boundary5, [0,1,2,3,4,5,6]⟩
private def row719 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row720 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row721 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row722 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row723 : ClassificationRow := .excluded ⟨boundary6, [0,1,2,3,4,5,6]⟩
private def row724 : ClassificationRow := .excluded ⟨boundary7, [0,1,2,3,4,5,6]⟩
private def row725 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,6,5]⟩
private def row726 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,6,5]⟩
private def row727 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,6,5]⟩
private def row728 : ClassificationRow := .excluded ⟨boundary8, [0,1,2,3,4,5,6]⟩
private def row729 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row730 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row731 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row732 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row733 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row734 : ClassificationRow := .excluded ⟨boundary10, [0,1,2,3,4,5,6]⟩
private def row735 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row736 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row737 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row738 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row739 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row740 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row741 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row742 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row743 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row744 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row745 : ClassificationRow := .excluded ⟨boundary11, [0,1,2,3,4,5,6]⟩
private def row746 : ClassificationRow := .excluded ⟨boundary12, [0,1,2,3,4,5,6]⟩
private def row747 : ClassificationRow := .excluded ⟨boundary13, [0,1,2,3,4,5,6]⟩
private def row748 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row749 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row750 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row751 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row752 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row753 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row754 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row755 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row756 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row757 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row758 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row759 : ClassificationRow := .excluded ⟨boundary14, [0,1,2,3,4,5,6]⟩
private def row760 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row761 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row762 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row763 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row764 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row765 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row766 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row767 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row768 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row769 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row770 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row771 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row772 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row773 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row774 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row775 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row776 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row777 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row778 : ClassificationRow := .excluded ⟨boundary15, [0,1,2,3,4,5,6]⟩
private def row779 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row780 : ClassificationRow := .excluded ⟨boundary16, [0,1,2,3,4,6,5]⟩
private def row781 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row782 : ClassificationRow := .excluded ⟨boundary16, [0,1,2,3,4,5,6]⟩
private def row783 : ClassificationRow := .excluded ⟨boundary17, [0,1,2,3,4,5,6]⟩
private def row784 : ClassificationRow := .excluded ⟨boundary18, [0,1,2,3,4,5,6]⟩
private def row785 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,3,4,5,6]⟩
private def row786 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,3,4,5,6]⟩
private def row787 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row788 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row789 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row790 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row791 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row792 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row793 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row794 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row795 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row796 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row797 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row798 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row799 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row800 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row801 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row802 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row803 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row804 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row805 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row806 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row807 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row808 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row809 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row810 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row811 : ClassificationRow := .excluded ⟨boundary20, [0,1,2,3,4,5,6]⟩
private def row812 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row813 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row814 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row815 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row816 : ClassificationRow := .excluded ⟨boundary21, [0,1,2,3,4,5,6]⟩
private def row817 : ClassificationRow := .excluded ⟨boundary21, [0,1,2,3,4,5,6]⟩
private def row818 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row819 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row820 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row821 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row822 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row823 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row824 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row825 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row826 : ClassificationRow := .excluded ⟨boundary22, [0,1,2,3,4,5,6]⟩
private def row827 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row828 : ClassificationRow := .excluded ⟨boundary23, [0,2,1,4,3,6,5]⟩
private def row829 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row830 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row831 : ClassificationRow := .excluded ⟨boundary23, [0,2,1,6,3,4,5]⟩
private def row832 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row833 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row834 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,6,5]⟩
private def row835 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row836 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row837 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row838 : ClassificationRow := .excluded ⟨boundary26, [0,1,2,3,4,5,6]⟩
private def row839 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row840 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row841 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row842 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row843 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row844 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row845 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row846 : ClassificationRow := .excluded ⟨boundary23, [0,1,2,3,4,5,6]⟩
private def row847 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row848 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row849 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row850 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row851 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row852 : ClassificationRow := .excluded ⟨boundary24, [0,1,2,3,4,5,6]⟩
private def row853 : ClassificationRow := .excluded ⟨boundary44, [0,2,1,4,3,5,6]⟩
private def row854 : ClassificationRow := .excluded ⟨boundary25, [0,1,2,3,4,5,6]⟩
private def row855 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,6,5]⟩
private def row856 : ClassificationRow := .excluded ⟨boundary28, [0,2,1,4,3,6,5]⟩
private def row857 : ClassificationRow := .excluded ⟨boundary26, [0,1,2,3,4,5,6]⟩
private def row858 : ClassificationRow := .excluded ⟨boundary27, [0,1,2,3,4,5,6]⟩
private def row859 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row860 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row861 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row862 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row863 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row864 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row865 : ClassificationRow := .excluded ⟨boundary28, [0,1,2,3,4,5,6]⟩
private def row866 : ClassificationRow := .excluded ⟨boundary29, [0,1,2,3,4,5,6]⟩
private def row867 : ClassificationRow := .excluded ⟨boundary49, [1,0,2,3,4,5,6]⟩
private def row868 : ClassificationRow := .excluded ⟨boundary30, [0,1,2,3,4,5,6]⟩
private def row869 : ClassificationRow := .excluded ⟨boundary31, [0,1,2,3,4,5,6]⟩
private def row870 : ClassificationRow := .excluded ⟨boundary27, [0,1,2,3,4,5,6]⟩
private def row871 : ClassificationRow := .excluded ⟨boundary32, [0,1,2,3,4,5,6]⟩
private def row872 : ClassificationRow := .excluded ⟨boundary32, [0,1,2,3,4,5,6]⟩
private def row873 : ClassificationRow := .excluded ⟨boundary44, [0,1,2,3,4,5,6]⟩
private def row874 : ClassificationRow := .excluded ⟨boundary33, [0,1,2,3,4,5,6]⟩
private def row875 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row876 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row877 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row878 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row879 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row880 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row881 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row882 : ClassificationRow := .excluded ⟨boundary34, [0,1,2,3,4,5,6]⟩
private def row883 : ClassificationRow := .excluded ⟨boundary35, [0,1,2,3,4,5,6]⟩
private def row884 : ClassificationRow := .excluded ⟨boundary35, [0,1,2,3,4,5,6]⟩
private def row885 : ClassificationRow := .excluded ⟨boundary36, [0,1,2,3,4,5,6]⟩
private def row886 : ClassificationRow := .excluded ⟨boundary36, [0,1,2,3,4,5,6]⟩
private def row887 : ClassificationRow := .excluded ⟨boundary48, [0,1,2,3,4,6,5]⟩
private def row888 : ClassificationRow := .excluded ⟨boundary37, [0,1,2,3,4,5,6]⟩
private def row889 : ClassificationRow := .excluded ⟨boundary38, [0,1,2,3,4,5,6]⟩
private def row890 : ClassificationRow := .excluded ⟨boundary39, [0,1,2,3,4,5,6]⟩
private def row891 : ClassificationRow := .excluded ⟨boundary40, [0,1,2,3,4,5,6]⟩
private def row892 : ClassificationRow := .excluded ⟨boundary41, [0,1,2,3,4,5,6]⟩
private def row893 : ClassificationRow := .excluded ⟨boundary42, [0,1,2,3,4,5,6]⟩
private def row894 : ClassificationRow := .excluded ⟨boundary39, [0,1,2,3,4,5,6]⟩
private def row895 : ClassificationRow := .excluded ⟨boundary39, [0,1,2,3,4,5,6]⟩
private def row896 : ClassificationRow := .excluded ⟨boundary40, [0,1,2,3,4,5,6]⟩
private def row897 : ClassificationRow := .excluded ⟨boundary43, [0,1,2,3,4,5,6]⟩
private def row898 : ClassificationRow := .excluded ⟨boundary42, [0,1,2,3,4,5,6]⟩
private def row899 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row900 : ClassificationRow := .excluded ⟨boundary44, [0,1,2,3,4,5,6]⟩
private def row901 : ClassificationRow := .excluded ⟨boundary45, [0,1,2,3,4,5,6]⟩
private def row902 : ClassificationRow := .excluded ⟨boundary46, [0,1,2,3,4,5,6]⟩
private def row903 : ClassificationRow := .excluded ⟨boundary27, [0,2,1,4,3,5,6]⟩
private def row904 : ClassificationRow := .excluded ⟨boundary47, [0,1,2,3,4,5,6]⟩
private def row905 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,6,4,5]⟩
private def row906 : ClassificationRow := .excluded ⟨boundary48, [0,1,2,3,4,5,6]⟩
private def row907 : ClassificationRow := .excluded ⟨boundary43, [0,1,2,3,4,6,5]⟩
private def row908 : ClassificationRow := .excluded ⟨boundary42, [0,1,2,3,4,6,5]⟩
private def row909 : ClassificationRow := .excluded ⟨boundary49, [0,1,2,3,4,5,6]⟩
private def row910 : ClassificationRow := .excluded ⟨boundary50, [0,1,2,3,4,5,6]⟩
private def row911 : ClassificationRow := .excluded ⟨boundary9, [1,2,3,4,5,0,6]⟩
private def row912 : ClassificationRow := .excluded ⟨boundary13, [0,1,2,3,4,5,6]⟩
private def row913 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row914 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row915 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row916 : ClassificationRow := .excluded ⟨boundary79, [0,2,1,3,4,5,6]⟩
private def row917 : ClassificationRow := .excluded ⟨boundary51, [0,1,2,3,4,5,6]⟩
private def row918 : ClassificationRow := .excluded ⟨boundary52, [0,1,2,3,4,5,6]⟩
private def row919 : ClassificationRow := .excluded ⟨boundary53, [0,1,2,3,4,5,6]⟩
private def row920 : ClassificationRow := .excluded ⟨boundary21, [0,1,2,3,4,5,6]⟩
private def row921 : ClassificationRow := .excluded ⟨boundary18, [0,1,2,3,4,5,6]⟩
private def row922 : ClassificationRow := .excluded ⟨boundary30, [0,1,2,3,4,5,6]⟩
private def row923 : ClassificationRow := .excluded ⟨boundary13, [1,2,3,4,0,5,6]⟩
private def row924 : ClassificationRow := .excluded ⟨boundary9, [1,2,3,4,0,5,6]⟩
private def row925 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,3,4,5,6]⟩
private def row926 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,3,4,5,6]⟩
private def row927 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row928 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row929 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,4,5,6,3]⟩
private def row930 : ClassificationRow := .excluded ⟨boundary19, [4,5,6,0,1,3,2]⟩
private def row931 : ClassificationRow := .excluded ⟨boundary19, [4,5,6,0,1,2,3]⟩
private def row932 : ClassificationRow := .excluded ⟨boundary19, [4,5,6,0,1,2,3]⟩
private def row933 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row934 : ClassificationRow := .excluded ⟨boundary13, [0,1,2,3,4,5,6]⟩
private def row935 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,4,5,3,6]⟩
private def row936 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row937 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row938 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row939 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row940 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row941 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row942 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row943 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row944 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row945 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row946 : ClassificationRow := .excluded ⟨boundary54, [0,1,2,3,4,5,6]⟩
private def row947 : ClassificationRow := .excluded ⟨boundary55, [0,1,2,3,4,5,6]⟩
private def row948 : ClassificationRow := .excluded ⟨boundary55, [0,1,2,3,4,5,6]⟩
private def row949 : ClassificationRow := .excluded ⟨boundary55, [0,1,2,3,4,5,6]⟩
private def row950 : ClassificationRow := .excluded ⟨boundary71, [1,0,6,2,3,4,5]⟩
private def row951 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,6,5]⟩
private def row952 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,6,5]⟩
private def row953 : ClassificationRow := .excluded ⟨boundary56, [0,1,2,3,4,5,6]⟩
private def row954 : ClassificationRow := .excluded ⟨boundary57, [0,1,2,3,4,5,6]⟩
private def row955 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row956 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row957 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row958 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row959 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row960 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row961 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row962 : ClassificationRow := .excluded ⟨boundary58, [0,1,2,3,4,5,6]⟩
private def row963 : ClassificationRow := .excluded ⟨boundary59, [0,1,2,3,4,5,6]⟩
private def row964 : ClassificationRow := .excluded ⟨boundary57, [0,1,2,3,4,5,6]⟩
private def row965 : ClassificationRow := .excluded ⟨boundary60, [0,1,2,3,4,5,6]⟩
private def row966 : ClassificationRow := .excluded ⟨boundary60, [0,1,2,3,4,5,6]⟩
private def row967 : ClassificationRow := .excluded ⟨boundary60, [0,1,2,3,4,5,6]⟩
private def row968 : ClassificationRow := .excluded ⟨boundary71, [0,1,2,3,4,6,5]⟩
private def row969 : ClassificationRow := .excluded ⟨boundary61, [0,1,2,3,4,5,6]⟩
private def row970 : ClassificationRow := .excluded ⟨boundary62, [0,1,2,3,4,5,6]⟩
private def row971 : ClassificationRow := .excluded ⟨boundary62, [0,1,2,3,4,5,6]⟩
private def row972 : ClassificationRow := .excluded ⟨boundary72, [0,1,2,3,4,6,5]⟩
private def row973 : ClassificationRow := .excluded ⟨boundary63, [0,1,2,3,4,5,6]⟩
private def row974 : ClassificationRow := .excluded ⟨boundary64, [0,1,2,3,4,5,6]⟩
private def row975 : ClassificationRow := .excluded ⟨boundary65, [0,1,2,3,4,5,6]⟩
private def row976 : ClassificationRow := .excluded ⟨boundary66, [0,1,2,3,4,5,6]⟩
private def row977 : ClassificationRow := .excluded ⟨boundary67, [0,1,2,3,4,5,6]⟩
private def row978 : ClassificationRow := .excluded ⟨boundary40, [4,5,6,3,2,0,1]⟩
private def row979 : ClassificationRow := .excluded ⟨boundary40, [4,5,6,3,2,0,1]⟩
private def row980 : ClassificationRow := .excluded ⟨boundary68, [0,1,2,3,4,5,6]⟩
private def row981 : ClassificationRow := .excluded ⟨boundary69, [0,1,2,3,4,5,6]⟩
private def row982 : ClassificationRow := .excluded ⟨boundary70, [0,1,2,3,4,5,6]⟩
private def row983 : ClassificationRow := .excluded ⟨boundary9, [1,0,2,3,4,5,6]⟩
private def row984 : ClassificationRow := .excluded ⟨boundary79, [0,6,2,1,3,4,5]⟩
private def row985 : ClassificationRow := .excluded ⟨boundary71, [0,1,2,3,4,5,6]⟩
private def row986 : ClassificationRow := .excluded ⟨boundary72, [0,1,2,3,4,5,6]⟩
private def row987 : ClassificationRow := .excluded ⟨boundary68, [0,1,2,3,4,6,5]⟩
private def row988 : ClassificationRow := .excluded ⟨boundary73, [0,1,2,3,4,5,6]⟩
private def row989 : ClassificationRow := .excluded ⟨boundary27, [2,3,4,1,0,5,6]⟩
private def row990 : ClassificationRow := .excluded ⟨boundary12, [1,0,2,3,4,5,6]⟩
private def row991 : ClassificationRow := .excluded ⟨boundary13, [1,0,2,3,4,5,6]⟩
private def row992 : ClassificationRow := .excluded ⟨boundary9, [1,0,2,3,4,5,6]⟩
private def row993 : ClassificationRow := .excluded ⟨boundary19, [0,1,3,2,4,5,6]⟩
private def row994 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row995 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row996 : ClassificationRow := .eqExample [0,1,2,6,5,4,3]
private def row997 : ClassificationRow := .excluded ⟨boundary74, [0,1,2,3,4,5,6]⟩
private def row998 : ClassificationRow := .excluded ⟨boundary75, [0,1,2,3,4,5,6]⟩
private def row999 : ClassificationRow := .excluded ⟨boundary76, [0,1,2,3,4,5,6]⟩
private def row1000 : ClassificationRow := .excluded ⟨boundary77, [0,1,2,3,4,5,6]⟩
private def row1001 : ClassificationRow := .excluded ⟨boundary27, [1,0,2,3,4,5,6]⟩
private def row1002 : ClassificationRow := .excluded ⟨boundary31, [0,1,4,3,2,5,6]⟩
private def row1003 : ClassificationRow := .excluded ⟨boundary27, [0,1,4,3,2,5,6]⟩
private def row1004 : ClassificationRow := .excluded ⟨boundary42, [1,6,5,4,3,2,0]⟩
private def row1005 : ClassificationRow := .excluded ⟨boundary38, [0,1,5,4,3,2,6]⟩
private def row1006 : ClassificationRow := .excluded ⟨boundary42, [0,1,6,5,4,3,2]⟩
private def row1007 : ClassificationRow := .excluded ⟨boundary39, [0,1,2,3,4,5,6]⟩
private def row1008 : ClassificationRow := .excluded ⟨boundary39, [0,1,2,3,4,5,6]⟩
private def row1009 : ClassificationRow := .excluded ⟨boundary40, [0,1,2,3,4,5,6]⟩
private def row1010 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row1011 : ClassificationRow := .excluded ⟨boundary43, [5,4,3,2,0,1,6]⟩
private def row1012 : ClassificationRow := .excluded ⟨boundary40, [5,4,3,2,0,1,6]⟩
private def row1013 : ClassificationRow := .excluded ⟨boundary39, [0,2,3,4,5,6,1]⟩
private def row1014 : ClassificationRow := .excluded ⟨boundary9, [5,4,3,1,0,2,6]⟩
private def row1015 : ClassificationRow := .excluded ⟨boundary47, [0,1,2,3,4,5,6]⟩
private def row1016 : ClassificationRow := .excluded ⟨boundary47, [4,3,2,5,6,0,1]⟩
private def row1017 : ClassificationRow := .excluded ⟨boundary9, [0,1,3,4,5,2,6]⟩
private def row1018 : ClassificationRow := .excluded ⟨boundary13, [0,1,2,3,4,5,6]⟩
private def row1019 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row1020 : ClassificationRow := .excluded ⟨boundary79, [6,0,1,2,3,4,5]⟩
private def row1021 : ClassificationRow := .excluded ⟨boundary78, [0,1,2,3,4,5,6]⟩
private def row1022 : ClassificationRow := .excluded ⟨boundary43, [4,3,2,0,1,6,5]⟩
private def row1023 : ClassificationRow := .excluded ⟨boundary27, [0,1,4,3,5,2,6]⟩
private def row1024 : ClassificationRow := .excluded ⟨boundary13, [0,1,3,2,4,5,6]⟩
private def row1025 : ClassificationRow := .excluded ⟨boundary9, [0,1,3,2,4,5,6]⟩
private def row1026 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,3,4,5,6]⟩
private def row1027 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1028 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1029 : ClassificationRow := .excluded ⟨boundary79, [0,1,2,3,4,5,6]⟩
private def row1030 : ClassificationRow := .excluded ⟨boundary79, [0,1,2,3,4,5,6]⟩
private def row1031 : ClassificationRow := .excluded ⟨boundary21, [0,2,1,3,4,5,6]⟩
private def row1032 : ClassificationRow := .excluded ⟨boundary18, [0,2,1,3,4,5,6]⟩
private def row1033 : ClassificationRow := .excluded ⟨boundary19, [0,1,2,3,4,5,6]⟩
private def row1034 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1035 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1036 : ClassificationRow := .excluded ⟨boundary9, [0,1,2,3,4,5,6]⟩
private def row1037 : ClassificationRow := .excluded ⟨boundary13, [0,1,2,3,4,5,6]⟩
private def row1038 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,4,5,3,6]⟩
private def row1039 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1040 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1041 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1042 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def row1043 : ClassificationRow := .excluded ⟨boundary2, [0,1,2,3,4,5,6]⟩
private def block0 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [], row0),
  (edgeList [(0,6)], row1),
  (edgeList [(0,6),(1,6)], row2),
  (edgeList [(0,6),(1,6),(2,6)], row3),
  (edgeList [(0,6),(1,6),(2,6),(3,6)], row4),
  (edgeList [(0,6),(1,6),(2,6),(3,6),(4,6)], row5),
  (edgeList [(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row6),
  (edgeList [(0,5),(1,6)], row7),
  (edgeList [(0,5),(0,6),(1,6)], row8),
  (edgeList [(0,5),(1,6),(2,6)], row9),
  (edgeList [(0,5),(0,6),(1,6),(2,6)], row10),
  (edgeList [(0,5),(1,6),(2,6),(3,6)], row11),
  (edgeList [(0,5),(0,6),(1,6),(2,6),(3,6)], row12),
  (edgeList [(0,5),(1,6),(2,6),(3,6),(4,6)], row13),
  (edgeList [(0,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row14),
  (edgeList [(0,5),(0,6),(5,6)], row15),
  (edgeList [(0,5),(0,6),(1,6),(5,6)], row16),
  (edgeList [(0,5),(0,6),(1,6),(2,6),(5,6)], row17),
  (edgeList [(0,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row18),
  (edgeList [(0,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row19),
]

private theorem checked0 : block0.all checked = true := by
  decide +kernel

private def block1 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,5),(1,5),(0,6),(1,6)], row20),
  (edgeList [(0,5),(1,5),(0,6),(2,6)], row21),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(2,6)], row22),
  (edgeList [(0,5),(1,5),(2,6),(3,6)], row23),
  (edgeList [(0,5),(1,5),(0,6),(2,6),(3,6)], row24),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)], row25),
  (edgeList [(0,5),(1,5),(2,6),(3,6),(4,6)], row26),
  (edgeList [(0,5),(1,5),(0,6),(2,6),(3,6),(4,6)], row27),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row28),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(5,6)], row29),
  (edgeList [(0,5),(1,5),(0,6),(2,6),(5,6)], row30),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(2,6),(5,6)], row31),
  (edgeList [(0,5),(1,5),(2,6),(3,6),(5,6)], row32),
  (edgeList [(0,5),(1,5),(0,6),(2,6),(3,6),(5,6)], row33),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row34),
  (edgeList [(0,5),(1,5),(2,6),(3,6),(4,6),(5,6)], row35),
  (edgeList [(0,5),(1,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row36),
  (edgeList [(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row37),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)], row38),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)], row39),
]

private theorem checked1 : block1.all checked = true := by
  decide +kernel

private def block2 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row40),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(3,6),(4,6)], row41),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row42),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row43),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row44),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row45),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row46),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row47),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row48),
  (edgeList [(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row49),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row50),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row51),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row52),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row53),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row54),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row55),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row56),
  (edgeList [(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row57),
  (edgeList [(0,4),(1,5),(2,6)], row58),
  (edgeList [(0,4),(1,5),(0,6),(2,6)], row59),
]

private theorem checked2 : block2.all checked = true := by
  decide +kernel

private def block3 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,5),(0,6),(1,6),(2,6)], row60),
  (edgeList [(0,4),(1,5),(2,6),(3,6)], row61),
  (edgeList [(0,4),(1,5),(0,6),(2,6),(3,6)], row62),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)], row63),
  (edgeList [(0,4),(1,5),(0,6),(4,6)], row64),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(4,6)], row65),
  (edgeList [(0,4),(1,5),(0,6),(2,6),(4,6)], row66),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(2,6),(4,6)], row67),
  (edgeList [(0,4),(1,5),(0,6),(2,6),(3,6),(4,6)], row68),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row69),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(4,6),(5,6)], row70),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row71),
  (edgeList [(0,4),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row72),
  (edgeList [(0,4),(0,5),(1,5),(1,6),(2,6)], row73),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)], row74),
  (edgeList [(0,4),(0,5),(1,5),(2,6),(3,6)], row75),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)], row76),
  (edgeList [(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)], row77),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)], row78),
  (edgeList [(0,4),(0,5),(1,5),(1,6),(4,6)], row79),
]

private theorem checked3 : block3.all checked = true := by
  decide +kernel

private def block4 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(4,6)], row80),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(2,6),(4,6)], row81),
  (edgeList [(0,4),(0,5),(1,5),(1,6),(2,6),(4,6)], row82),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(4,6)], row83),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(2,6),(3,6),(4,6)], row84),
  (edgeList [(0,4),(0,5),(1,5),(1,6),(2,6),(3,6),(4,6)], row85),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row86),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(5,6)], row87),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(2,6),(5,6)], row88),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(5,6)], row89),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(2,6),(3,6),(5,6)], row90),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row91),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(4,6),(5,6)], row92),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row93),
  (edgeList [(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row94),
  (edgeList [(0,4),(1,5),(2,5),(1,6),(2,6)], row95),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)], row96),
  (edgeList [(0,4),(1,5),(2,5),(1,6),(3,6)], row97),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)], row98),
  (edgeList [(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)], row99),
]

private theorem checked4 : block4.all checked = true := by
  decide +kernel

private def block5 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row100),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(4,6)], row101),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(4,6)], row102),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row103),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(3,6),(4,6)], row104),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row105),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row106),
  (edgeList [(0,4),(1,5),(2,5),(1,6),(2,6),(5,6)], row107),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row108),
  (edgeList [(0,4),(1,5),(2,5),(1,6),(3,6),(5,6)], row109),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row110),
  (edgeList [(0,4),(1,5),(2,5),(1,6),(2,6),(3,6),(5,6)], row111),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row112),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(4,6),(5,6)], row113),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row114),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row115),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row116),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row117),
  (edgeList [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row118),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)], row119),
]

private theorem checked5 : block5.all checked = true := by
  decide +kernel

private def block6 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)], row120),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)], row121),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row122),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(4,6)], row123),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(4,6)], row124),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row125),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6)], row126),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(3,6),(4,6)], row127),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row128),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row129),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row130),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row131),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row132),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(5,6)], row133),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row134),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(4,6),(5,6)], row135),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row136),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(4,6),(5,6)], row137),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row138),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row139),
]

private theorem checked6 : block6.all checked = true := by
  decide +kernel

private def block7 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(3,6),(4,6),(5,6)], row140),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row141),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row142),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row143),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)], row144),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row145),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(4,6)], row146),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row147),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row148),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row149),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row150),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row151),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(4,6),(5,6)], row152),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row153),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row154),
  (edgeList [(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row155),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row156),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row157),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row158),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row159),
]

private theorem checked7 : block7.all checked = true := by
  decide +kernel

private def block8 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row160),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row161),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(4,6),(5,6)], row162),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row163),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row164),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row165),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row166),
  (edgeList [(0,4),(0,5),(4,5),(0,6),(4,6),(5,6)], row167),
  (edgeList [(0,4),(0,5),(4,5),(0,6),(1,6),(4,6),(5,6)], row168),
  (edgeList [(0,4),(0,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row169),
  (edgeList [(0,4),(0,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row170),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(1,6),(4,6)], row171),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(2,6),(4,6)], row172),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(4,6)], row173),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row174),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row175),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(1,6),(4,6),(5,6)], row176),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(2,6),(4,6),(5,6)], row177),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row178),
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row179),
]

private theorem checked8 : block8.all checked = true := by
  decide +kernel

private def block9 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row180),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6)], row181),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row182),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row183),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row184),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row185),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row186),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row187),
  (edgeList [(0,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row188),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)], row189),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)], row190),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)], row191),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(4,6)], row192),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(4,6)], row193),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6),(4,6)], row194),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row195),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(4,6),(5,6)], row196),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row197),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row198),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)], row199),
]

private theorem checked9 : block9.all checked = true := by
  decide +kernel

private def block10 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)], row200),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)], row201),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)], row202),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)], row203),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)], row204),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row205),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(4,6)], row206),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(4,6)], row207),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row208),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(3,6),(4,6)], row209),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(3,6),(4,6)], row210),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row211),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(2,6),(3,6),(4,6)], row212),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(2,6),(3,6),(4,6)], row213),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row214),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row215),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row216),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(4,6),(5,6)], row217),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row218),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row219),
]

private theorem checked10 : block10.all checked = true := by
  decide +kernel

private def block11 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(3,6),(4,6),(5,6)], row220),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row221),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row222),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row223),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)], row224),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)], row225),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(2,6),(3,6)], row226),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)], row227),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row228),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(4,6)], row229),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(4,6)], row230),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row231),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6)], row232),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row233),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(2,6),(3,6),(4,6)], row234),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6)], row235),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row236),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row237),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row238),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(2,6),(3,6),(5,6)], row239),
]

private theorem checked11 : block11.all checked = true := by
  decide +kernel

private def block12 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(5,6)], row240),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row241),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row242),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(4,6),(5,6)], row243),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row244),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row245),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row246),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(2,6),(3,6),(4,6),(5,6)], row247),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row248),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row249),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row250),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(4,6)], row251),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row252),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row253),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row254),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row255),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row256),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row257),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)], row258),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)], row259),
]

private theorem checked12 : block12.all checked = true := by
  decide +kernel

private def block13 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row260),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row261),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6)], row262),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row263),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row264),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row265),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row266),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row267),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row268),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row269),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row270),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row271),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row272),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row273),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(2,6),(3,6),(4,6),(5,6)], row274),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row275),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row276),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row277),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row278),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row279),
]

private theorem checked13 : block13.all checked = true := by
  decide +kernel

private def block14 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(4,6)], row280),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row281),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(2,6),(3,6),(4,6)], row282),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row283),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row284),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row285),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row286),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row287),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row288),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(2,6),(3,6),(4,6),(5,6)], row289),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row290),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row291),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(4,6),(5,6)], row292),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(2,6),(4,6),(5,6)], row293),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row294),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5),(2,6),(3,6),(4,6),(5,6)], row295),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row296),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row297),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(1,6),(2,6),(4,6),(5,6)], row298),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row299),
]

private theorem checked14 : block14.all checked = true := by
  decide +kernel

private def block15 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row300),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(1,6),(3,6),(4,6),(5,6)], row301),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row302),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row303),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row304),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6)], row305),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row306),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row307),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row308),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row309),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row310),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(2,6),(3,6),(4,6),(5,6)], row311),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row312),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row313),
  (edgeList [(0,4),(1,4),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row314),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row315),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6)], row316),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row317),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row318),
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row319),
]

private theorem checked15 : block15.all checked = true := by
  decide +kernel

private def block16 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row320),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row321),
  (edgeList [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row322),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)], row323),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)], row324),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row325),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row326),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row327),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row328),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row329),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row330),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row331),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)], row332),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row333),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row334),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row335),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row336),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row337),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row338),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row339),
]

private theorem checked16 : block16.all checked = true := by
  decide +kernel

private def block17 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row340),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row341),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row342),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row343),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row344),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row345),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row346),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row347),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row348),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row349),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row350),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row351),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row352),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row353),
  (edgeList [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row354),
  (edgeList [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row355),
  (edgeList [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row356),
  (edgeList [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row357),
  (edgeList [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row358),
  (edgeList [(0,3),(1,4),(2,5),(0,6),(3,6)], row359),
]

private theorem checked17 : block17.all checked = true := by
  decide +kernel

private def block18 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(2,5),(0,6),(1,6),(3,6)], row360),
  (edgeList [(0,3),(1,4),(2,5),(0,6),(1,6),(2,6),(3,6)], row361),
  (edgeList [(0,3),(1,4),(2,5),(0,6),(1,6),(3,6),(4,6)], row362),
  (edgeList [(0,3),(1,4),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row363),
  (edgeList [(0,3),(1,4),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row364),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)], row365),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(2,6),(3,6)], row366),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(2,6),(3,6)], row367),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)], row368),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row369),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(1,6),(4,6)], row370),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(4,6)], row371),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(1,6),(2,6),(4,6)], row372),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row373),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row374),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row375),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row376),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(2,6),(5,6)], row377),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row378),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(2,6),(3,6),(5,6)], row379),
]

private theorem checked18 : block18.all checked = true := by
  decide +kernel

private def block19 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row380),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row381),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row382),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row383),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)], row384),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)], row385),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)], row386),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row387),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6)], row388),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row389),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(2,6),(3,6),(4,6)], row390),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6)], row391),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row392),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row393),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(3,6),(5,6)], row394),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row395),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(5,6)], row396),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(5,6)], row397),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row398),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row399),
]

private theorem checked19 : block19.all checked = true := by
  decide +kernel

private def block20 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row400),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(2,6),(3,6),(4,6),(5,6)], row401),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row402),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row403),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(1,6),(4,6)], row404),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(4,6)], row405),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(1,6),(2,6),(4,6)], row406),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row407),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row408),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row409),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(3,6),(5,6)], row410),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row411),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row412),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row413),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row414),
  (edgeList [(0,3),(1,4),(0,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row415),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)], row416),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row417),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(4,6)], row418),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(1,6),(2,6),(4,6)], row419),
]

private theorem checked20 : block20.all checked = true := by
  decide +kernel

private def block21 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row420),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(3,6),(4,6)], row421),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row422),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row423),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row424),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row425),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row426),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row427),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row428),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row429),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row430),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row431),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row432),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row433),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row434),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)], row435),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row436),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6)], row437),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row438),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row439),
]

private theorem checked21 : block21.all checked = true := by
  decide +kernel

private def block22 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row440),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row441),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row442),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row443),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row444),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row445),
  (edgeList [(0,3),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row446),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row447),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row448),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row449),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row450),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row451),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row452),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row453),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row454),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row455),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row456),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row457),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row458),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row459),
]

private theorem checked22 : block22.all checked = true := by
  decide +kernel

private def block23 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row460),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row461),
  (edgeList [(0,3),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row462),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(2,6),(3,6)], row463),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(2,6),(3,6)], row464),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(1,6),(2,6),(3,6)], row465),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row466),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(2,6),(4,6)], row467),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(1,6),(2,6),(4,6)], row468),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row469),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(3,6),(4,6)], row470),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row471),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6)], row472),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row473),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row474),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row475),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row476),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(2,6),(3,6),(5,6)], row477),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row478),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row479),
]

private theorem checked23 : block23.all checked = true := by
  decide +kernel

private def block24 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row480),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row481),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)], row482),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row483),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(4,6)], row484),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(1,6),(2,6),(4,6)], row485),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row486),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row487),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6)], row488),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row489),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row490),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row491),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row492),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(5,6)], row493),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row494),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(4,6),(5,6)], row495),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row496),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row497),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row498),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row499),
]

private theorem checked24 : block24.all checked = true := by
  decide +kernel

private def block25 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row500),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row501),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row502),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(1,6),(2,6),(4,6)], row503),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row504),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(1,6),(3,6),(4,6)], row505),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row506),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row507),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row508),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row509),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row510),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row511),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row512),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row513),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row514),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row515),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row516),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)], row517),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)], row518),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row519),
]

private theorem checked25 : block25.all checked = true := by
  decide +kernel

private def block26 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row520),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6)], row521),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row522),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row523),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row524),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row525),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row526),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row527),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row528),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row529),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row530),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row531),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row532),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row533),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row534),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row535),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row536),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row537),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row538),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)], row539),
]

private theorem checked26 : block26.all checked = true := by
  decide +kernel

private def block27 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row540),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row541),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(2,6),(4,6)], row542),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row543),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row544),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row545),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row546),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row547),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row548),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row549),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row550),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row551),
  (edgeList [(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row552),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row553),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6)], row554),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row555),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row556),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row557),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row558),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row559),
]

private theorem checked27 : block27.all checked = true := by
  decide +kernel

private def block28 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row560),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(4,6),(5,6)], row561),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row562),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row563),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row564),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row565),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row566),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row567),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row568),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(4,6),(5,6)], row569),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(2,6),(4,6),(5,6)], row570),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row571),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row572),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row573),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row574),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row575),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row576),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row577),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6)], row578),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row579),
]

private theorem checked28 : block28.all checked = true := by
  decide +kernel

private def block29 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row580),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row581),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row582),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row583),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row584),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row585),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row586),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row587),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row588),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row589),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row590),
  (edgeList [(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row591),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(3,6)], row592),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(3,6)], row593),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row594),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row595),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row596),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(1,6),(2,6),(4,6),(5,6)], row597),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row598),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row599),
]

private theorem checked29 : block29.all checked = true := by
  decide +kernel

private def block30 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)], row600),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row601),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(4,6)], row602),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row603),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6)], row604),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row605),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row606),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row607),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6)], row608),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(3,6),(5,6)], row609),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row610),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(5,6)], row611),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row612),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(4,6),(5,6)], row613),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row614),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row615),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row616),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row617),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row618),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(1,6),(2,6),(4,6)], row619),
]

private theorem checked30 : block30.all checked = true := by
  decide +kernel

private def block31 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row620),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row621),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(3,6),(5,6)], row622),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row623),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row624),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row625),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row626),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row627),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)], row628),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row629),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(4,6)], row630),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row631),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row632),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row633),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row634),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row635),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row636),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row637),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row638),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row639),
]

private theorem checked31 : block31.all checked = true := by
  decide +kernel

private def block32 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row640),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row641),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row642),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row643),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row644),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(4,6)], row645),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row646),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(3,6),(4,6)], row647),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row648),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row649),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row650),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row651),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row652),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row653),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row654),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row655),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(4,5),(1,6),(2,6),(4,6),(5,6)], row656),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row657),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row658),
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row659),
]

private theorem checked32 : block32.all checked = true := by
  decide +kernel

private def block33 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(2,4),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row660),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6)], row661),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(3,6),(4,6)], row662),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row663),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(1,6),(2,6),(3,6),(4,6)], row664),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row665),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row666),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row667),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row668),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row669),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row670),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row671),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row672),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row673),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row674),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row675),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row676),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row677),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row678),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row679),
]

private theorem checked33 : block33.all checked = true := by
  decide +kernel

private def block34 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row680),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row681),
  (edgeList [(0,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row682),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)], row683),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)], row684),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6)], row685),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row686),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row687),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row688),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row689),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(3,6),(4,6),(5,6)], row690),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row691),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row692),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row693),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)], row694),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6)], row695),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row696),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row697),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row698),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row699),
]

private theorem checked34 : block34.all checked = true := by
  decide +kernel

private def block35 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row700),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row701),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row702),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row703),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row704),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row705),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row706),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row707),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row708),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row709),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row710),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row711),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row712),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row713),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row714),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row715),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row716),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row717),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row718),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row719),
]

private theorem checked35 : block35.all checked = true := by
  decide +kernel

private def block36 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row720),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row721),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row722),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row723),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row724),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row725),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(3,6),(4,6),(5,6)], row726),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row727),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row728),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row729),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row730),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row731),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row732),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row733),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row734),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row735),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row736),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row737),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row738),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row739),
]

private theorem checked36 : block36.all checked = true := by
  decide +kernel

private def block37 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row740),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row741),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row742),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row743),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row744),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row745),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row746),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row747),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row748),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(3,5),(4,5),(0,6),(3,6),(4,6),(5,6)], row749),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row750),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row751),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row752),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row753),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row754),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row755),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row756),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row757),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row758),
  (edgeList [(0,3),(0,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row759),
]

private theorem checked37 : block37.all checked = true := by
  decide +kernel

private def block38 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row760),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row761),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row762),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row763),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row764),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row765),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row766),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row767),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row768),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row769),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row770),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row771),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row772),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row773),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row774),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row775),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row776),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row777),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row778),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row779),
]

private theorem checked38 : block38.all checked = true := by
  decide +kernel

private def block39 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row780),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row781),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row782),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row783),
  (edgeList [(0,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row784),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row785),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row786),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row787),
  (edgeList [(0,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row788),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)], row789),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row790),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6)], row791),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row792),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row793),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row794),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row795),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row796),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row797),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(4,6),(5,6)], row798),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row799),
]

private theorem checked39 : block39.all checked = true := by
  decide +kernel

private def block40 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row800),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row801),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row802),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row803),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row804),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row805),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row806),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row807),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row808),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row809),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row810),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row811),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6)], row812),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row813),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row814),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row815),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row816),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row817),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row818),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row819),
]

private theorem checked40 : block40.all checked = true := by
  decide +kernel

private def block41 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row820),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(4,6)], row821),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(4,6)], row822),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row823),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6),(5,6)], row824),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row825),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row826),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(4,6)], row827),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(4,6)], row828),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row829),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row830),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row831),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row832),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row833),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row834),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row835),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row836),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row837),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row838),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row839),
]

private theorem checked41 : block41.all checked = true := by
  decide +kernel

private def block42 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row840),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row841),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row842),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row843),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row844),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row845),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row846),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row847),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row848),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row849),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row850),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row851),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row852),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row853),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row854),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row855),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row856),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row857),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row858),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row859),
]

private theorem checked42 : block42.all checked = true := by
  decide +kernel

private def block43 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6)], row860),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row861),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row862),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row863),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row864),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row865),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row866),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row867),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row868),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row869),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row870),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6),(4,6)], row871),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row872),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row873),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row874),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row875),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row876),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row877),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(5,6)], row878),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row879),
]

private theorem checked43 : block43.all checked = true := by
  decide +kernel

private def block44 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row880),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row881),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row882),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row883),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row884),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(5,6)], row885),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row886),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row887),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row888),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row889),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row890),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row891),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row892),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row893),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row894),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row895),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row896),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row897),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row898),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row899),
]

private theorem checked44 : block44.all checked = true := by
  decide +kernel

private def block45 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row900),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row901),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row902),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row903),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row904),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row905),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row906),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row907),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row908),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row909),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row910),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row911),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row912),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row913),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row914),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row915),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row916),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row917),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(1,6),(2,6),(3,6),(4,6),(5,6)], row918),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row919),
]

private theorem checked45 : block45.all checked = true := by
  decide +kernel

private def block46 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row920),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row921),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row922),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row923),
  (edgeList [(0,3),(1,3),(0,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row924),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], row925),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row926),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row927),
  (edgeList [(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row928),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row929),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row930),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row931),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row932),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row933),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row934),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row935),
  (edgeList [(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row936),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(1,5),(3,5),(0,6),(2,6),(4,6)], row937),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row938),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row939),
]

private theorem checked46 : block46.all checked = true := by
  decide +kernel

private def block47 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,2),(1,3),(0,4),(2,4),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row940),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row941),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row942),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row943),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(3,6),(5,6)], row944),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row945),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row946),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row947),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row948),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row949),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row950),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(4,6),(5,6)], row951),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row952),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row953),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row954),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(2,5),(4,5),(0,6),(2,6),(4,6),(5,6)], row955),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row956),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row957),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6)], row958),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row959),
]

private theorem checked47 : block47.all checked = true := by
  decide +kernel

private def block48 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row960),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row961),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row962),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row963),
  (edgeList [(0,2),(1,3),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row964),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row965),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row966),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row967),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row968),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row969),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row970),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row971),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row972),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row973),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row974),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6)], row975),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row976),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6)], row977),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row978),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row979),
]

private theorem checked48 : block48.all checked = true := by
  decide +kernel

private def block49 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row980),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row981),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row982),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row983),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row984),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row985),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row986),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row987),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row988),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row989),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row990),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row991),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row992),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row993),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row994),
  (edgeList [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row995),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6)], row996),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row997),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row998),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row999),
]

private theorem checked49 : block49.all checked = true := by
  decide +kernel

private def block50 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row1000),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1001),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1002),
  (edgeList [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1003),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1004),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1005),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6),(4,6)], row1006),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1007),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(5,6)], row1008),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row1009),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1010),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(4,6),(5,6)], row1011),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row1012),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row1013),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1014),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1015),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row1016),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1017),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1018),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1019),
]

private theorem checked50 : block50.all checked = true := by
  decide +kernel

private def block51 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(3,6),(4,6),(5,6)], row1020),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row1021),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1022),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1023),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1024),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1025),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1026),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1027),
  (edgeList [(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1028),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(2,6),(3,6),(4,6),(5,6)], row1029),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1030),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1031),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1032),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1033),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1034),
  (edgeList [(0,2),(0,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1035),
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1036),
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)], row1037),
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1038),
  (edgeList [(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1039),
]

private theorem checked51 : block51.all checked = true := by
  decide +kernel

private def block52 : List (Finset (Sym2 (Fin 7)) × ClassificationRow) := [
  (edgeList [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1040),
  (edgeList [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1041),
  (edgeList [(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1042),
  (edgeList [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)], row1043),
]

private theorem checked52 : block52.all checked = true := by
  decide +kernel

private def table : List (Finset (Sym2 (Fin 7)) × ClassificationRow) :=
  block0 ++
  block1 ++
  block2 ++
  block3 ++
  block4 ++
  block5 ++
  block6 ++
  block7 ++
  block8 ++
  block9 ++
  block10 ++
  block11 ++
  block12 ++
  block13 ++
  block14 ++
  block15 ++
  block16 ++
  block17 ++
  block18 ++
  block19 ++
  block20 ++
  block21 ++
  block22 ++
  block23 ++
  block24 ++
  block25 ++
  block26 ++
  block27 ++
  block28 ++
  block29 ++
  block30 ++
  block31 ++
  block32 ++
  block33 ++
  block34 ++
  block35 ++
  block36 ++
  block37 ++
  block38 ++
  block39 ++
  block40 ++
  block41 ++
  block42 ++
  block43 ++
  block44 ++
  block45 ++
  block46 ++
  block47 ++
  block48 ++
  block49 ++
  block50 ++
  block51 ++
  block52
private theorem table_checked : table.all checked = true := by
  simp only [table, List.all_append, Bool.true_and,
    checked0,
    checked1,
    checked2,
    checked3,
    checked4,
    checked5,
    checked6,
    checked7,
    checked8,
    checked9,
    checked10,
    checked11,
    checked12,
    checked13,
    checked14,
    checked15,
    checked16,
    checked17,
    checked18,
    checked19,
    checked20,
    checked21,
    checked22,
    checked23,
    checked24,
    checked25,
    checked26,
    checked27,
    checked28,
    checked29,
    checked30,
    checked31,
    checked32,
    checked33,
    checked34,
    checked35,
    checked36,
    checked37,
    checked38,
    checked39,
    checked40,
    checked41,
    checked42,
    checked43,
    checked44,
    checked45,
    checked46,
    checked47,
    checked48,
    checked49,
    checked50,
    checked51,
    checked52]

theorem order_seven : weissClasses 7 1 := by
  apply seven_classes_of_certificates table
  · change coverGraphs reps7
    exact cover7
  · exact example7_half
  · exact table_checked

#print axioms order_seven

end WeissExecutableCount
