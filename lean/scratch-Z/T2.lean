import QuiverMutation.Exec.PerProgram

namespace Exec

open WordProblem Tang QuiverMutation

/-- Splits a character list at spaces and newlines (dropping empty tokens). -/
def tmTokens (cs : List Char) : List (List Char) :=
  ((cs.splitOn ' ').flatMap (·.splitOn '\n')).filter (· ≠ [])

/-- A decimal numeral. -/
def tmNat? (t : List Char) : Option ℕ :=
  if t ≠ [] ∧ t.all Char.isDigit then some (t.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- A direction letter. -/
def tmDir? : List Char → Option Turing.Dir
  | ['L'] => some .left
  | ['R'] => some .right
  | _ => none

/-- Rows `q r w D q'`. -/
def tmRows : List (List Char) → Option (List (ℕ × ℕ × ℕ × Turing.Dir × ℕ))
  | q :: r :: w :: d :: y :: rest => do
      let q ← tmNat? q
      let r ← tmNat? r
      let w ← tmNat? w
      let d ← tmDir? d
      let y ← tmNat? y
      let rest ← tmRows rest
      pure ((q, r, w, d, y) :: rest)
  | [] => some []
  | _ => none

/-- Reads a table file (`#! start 0` then rows `q r w D q'` sorted by `(q, r)`, two symbols) into
the standard-machine list of `PerProgram`, with one extra state (the halt label) without rows. -/
def parseTM (s : String) : Option (List StdEntry) :=
  match tmTokens s.toList with
  | ['#', '!'] :: ['s', 't', 'a', 'r', 't'] :: ['0'] :: rest => do
      let rows ← tmRows rest
      if (rows.zipIdx.all fun x => x.1.1 = x.2 / 2 ∧ x.1.2.1 = x.2 % 2) then
        some (rows.map (fun x => some (x.2.2.1, x.2.2.2.1, x.2.2.2.2)) ++ [none, none])
      else none
  | _ => none

/-- The file `K211.tm`, verbatim. -/
def k211String : String := "#! start 0
0 0 1 R 1
0 1 1 R 0
1 0 0 R 2
1 1 0 R 0
2 0 1 R 3
2 1 1 L 4
3 0 1 L 5
3 1 1 L 6
4 0 0 L 5
4 1 1 L 4
5 0 0 L 7
5 1 1 L 4
6 0 0 L 8
6 1 0 L 9
7 0 1 R 10
7 1 0 L 7
8 0 0 L 7
8 1 0 L 8
9 0 1 L 6
9 1 1 L 9
10 0 0 R 10
10 1 0 R 11
11 0 0 L 12
11 1 0 R 11
12 0 1 L 13
12 1 0 L 13
13 0 0 L 13
13 1 1 L 14
14 0 0 L 15
14 1 1 L 14
15 0 0 R 16
15 1 1 R 17
16 0 1 R 16
16 1 1 L 18
17 0 0 L 14
17 1 0 L 19
18 0 0 R 20
18 1 1 L 15
19 0 0 R 21
19 1 0 L 20
20 0 0 L 14
20 1 0 L 17
21 0 0 R 21
21 1 1 R 22
22 0 0 R 23
22 1 1 R 24
23 0 0 R 25
23 1 1 R 26
24 0 0 R 27
24 1 1 R 28
25 0 0 R 29
25 1 0 L 5
26 0 0 R 30
26 1 1 R 31
27 0 0 R 32
27 1 1 R 33
28 0 0 R 34
28 1 1 R 35
29 0 0 L 36
29 1 0 R 37
30 0 0 R 38
30 1 1 R 39
31 0 0 R 38
31 1 1 R 40
32 0 0 R 41
32 1 1 R 42
33 0 0 R 43
33 1 1 R 44
34 0 0 R 45
34 1 1 R 46
35 0 0 R 40
35 1 1 R 47
36 0 0 L 28
36 1 1 R 48
37 0 0 R 49
37 1 1 R 37
38 0 0 L 36
38 1 0 R 50
39 0 0 R 29
39 1 1 L 51
40 0 0 L 52
40 1 1 L 53
41 0 0 R 29
41 1 1 R 54
42 0 0 R 55
42 1 1 R 39
43 0 0 R 56
43 1 0 R 57
44 0 0 R 58
44 1 0 L 12
45 0 0 R 56
45 1 0 R 59
46 0 0 R 60
46 1 1 R 61
47 0 0 R 62
47 1 1 R 63
48 0 0 R 64
48 1 1 R 65
49 0 0 R 12
49 1 1 R 49
50 0 0 R 66
50 1 1 R 50
51 0 0 R 67
51 1 1 L 68
52 0 0 R 69
52 1 1 R 70
53 0 0 R 43
53 1 1 R 71
54 0 0 R 69
54 1 1 R 72
55 0 0 L 73
55 1 1 L 54
56 0 0 L 74
56 1 0 R 0
57 0 0 R 75
57 1 1 R 57
58 0 0 R 76
58 1 0 R 59
59 0 0 R 77
59 1 1 R 59
60 0 0 R 45
60 1 1 R 78
61 0 0 R 79
61 1 1 R 68
62 0 0 R 80
62 1 1 R 211
63 0 0 L 81
63 1 1 R 53
64 0 0 L 82
64 1 1 L 83
65 0 0 R 84
65 1 1 R 85
66 0 0 R 59
66 1 1 R 66
67 0 0 R 56
67 1 0 R 77
68 0 0 R 86
68 1 1 R 53
69 0 0 R 76
69 1 0 R 66
70 0 0 L 27
70 1 1 R 87
71 0 0 R 88
71 1 0 L 12
72 0 0 R 89
72 1 0 L 90
73 0 0 R 91
73 1 1 R 90
74 0 1 R 74
74 1 1 L 13
75 0 0 R 50
75 1 1 R 75
76 0 0 L 74
76 1 0 R 92
77 0 0 R 93
77 1 1 R 77
78 0 0 R 36
78 1 1 R 94
79 0 0 R 73
79 1 1 R 95
80 0 0 R 96
80 1 1 R 97
81 0 0 R 98
81 1 1 R 99
82 0 0 L 100
82 1 1 L 101
83 0 0 R 102
83 1 1 R 103
84 0 0 R 104
84 1 1 R 105
85 0 0 R 106
85 1 1 R 80
86 0 0 R 107
86 1 1 R 108
87 0 0 R 109
87 1 0 L 12
88 0 0 L 41
88 1 1 L 86
89 0 0 R 110
89 1 1 R 111
90 0 0 R 40
90 1 0 L 12
91 0 0 R 56
91 1 0 R 93
92 0 0 R 112
92 1 1 R 92
93 0 0 R 37
93 1 1 R 93
94 0 0 R 113
94 1 1 R 114
95 0 0 R 115
95 1 1 R 116
96 0 0 R 117
96 1 1 R 43
97 0 0 R 118
97 1 1 R 119
98 0 0 R 32
98 1 1 R 120
99 0 0 R 121
99 1 1 R 122
100 0 0 R 104
100 1 1 R 123
101 0 0 R 124
101 1 1 R 125
102 0 0 R 126
102 1 1 R 127
103 0 0 R 128
103 1 1 R 129
104 0 0 R 79
104 1 1 R 130
105 0 0 R 79
105 1 1 R 131
106 0 0 R 132
106 1 1 R 133
107 0 0 R 56
107 1 0 R 75
108 0 0 R 109
108 1 1 R 55
109 0 0 R 76
109 1 0 R 93
110 0 0 R 43
110 1 0 L 11
111 0 0 R 55
111 1 1 R 90
112 0 1 R 0
112 1 1 R 92
113 0 0 R 81
113 1 1 R 73
114 0 0 L 134
114 1 1 R 105
115 0 0 R 135
115 1 1 R 87
116 0 0 R 136
116 1 1 R 137
117 0 0 R 107
117 1 1 R 119
118 0 0 L 138
118 1 0 L 13
119 0 0 R 110
119 1 0 L 8
120 0 0 R 139
120 1 1 R 105
121 0 0 R 140
121 1 1 R 137
122 0 0 R 136
122 1 1 R 141
123 0 0 R 142
123 1 1 R 128
124 0 0 R 109
124 1 1 R 109
125 0 0 R 143
125 1 1 R 144
126 0 0 R 105
126 1 1 R 104
127 0 0 R 99
127 1 1 R 124
128 0 0 R 127
128 1 1 R 99
129 0 0 R 64
129 1 1 R 109
130 0 0 R 145
130 1 1 R 33
131 0 0 R 51
131 1 1 R 139
132 0 0 R 63
132 1 1 R 146
133 0 0 R 147
133 1 1 R 148
134 0 0 R 149
134 1 1 R 150
135 0 0 L 36
135 1 0 R 49
136 0 0 R 151
136 1 1 R 152
137 0 0 R 55
137 1 1 R 140
138 0 0 R 86
138 1 1 R 151
139 0 0 R 43
139 1 1 R 153
140 0 0 R 135
140 1 1 L 70
141 0 0 R 55
141 1 1 R 154
142 0 0 R 155
142 1 1 R 156
143 0 0 R 157
143 1 1 R 158
144 0 0 L 159
144 1 1 R 160
145 0 0 R 45
145 1 1 L 138
146 0 0 R 99
146 1 1 R 161
147 0 0 R 144
147 1 1 R 134
148 0 0 R 111
148 1 1 R 51
149 0 0 R 156
149 1 1 R 162
150 0 0 R 80
150 1 1 R 118
151 0 0 R 91
151 1 1 R 88
152 0 0 L 52
152 1 1 R 163
153 0 0 R 152
153 1 0 L 12
154 0 0 R 164
154 1 0 L 12
155 0 0 R 105
155 1 1 R 61
156 0 0 R 99
156 1 1 L 103
157 0 0 R 61
157 1 1 R 83
158 0 0 R 165
158 1 1 R 166
159 0 0 R 127
159 1 1 R 167
160 0 0 R 61
160 1 1 R 104
161 0 0 R 81
161 1 1 R 126
162 0 0 R 168
162 1 1 R 169
163 0 0 R 52
163 1 1 L 39
164 0 0 R 124
164 1 1 R 124
165 0 0 R 84
165 1 1 R 156
166 0 0 R 170
166 1 1 R 156
167 0 0 R 114
167 1 1 R 171
168 0 0 R 99
168 1 1 R 172
169 0 0 R 173
169 1 1 R 174
170 0 0 R 104
170 1 1 R 61
171 0 0 R 102
171 1 1 R 175
172 0 0 R 165
172 1 1 R 176
173 0 0 R 177
173 1 1 R 178
174 0 0 R 179
174 1 1 R 180
175 0 0 R 181
175 1 1 R 104
176 0 0 R 124
176 1 1 R 166
177 0 0 R 182
177 1 1 R 183
178 0 0 L 184
178 1 1 R 185
179 0 0 L 186
179 1 1 L 83
180 0 0 R 178
180 1 1 R 145
181 0 0 R 82
181 1 1 R 178
182 0 0 R 187
182 1 1 R 159
183 0 0 R 186
183 1 1 R 188
184 0 0 R 179
184 1 1 R 189
185 0 0 R 82
185 1 1 R 99
186 0 0 R 168
186 1 1 R 82
187 0 0 R 124
187 1 1 R 179
188 0 0 R 128
188 1 1 R 190
189 0 0 R 179
189 1 1 R 191
190 0 0 R 192
190 1 1 R 184
191 0 0 R 193
191 1 1 R 194
192 0 0 R 195
192 1 1 R 196
193 0 0 R 185
193 1 1 R 178
194 0 0 R 197
194 1 1 R 193
195 0 0 R 198
195 1 1 R 181
196 0 0 R 142
196 1 1 R 199
197 0 0 R 179
197 1 1 R 200
198 0 0 R 101
198 1 1 R 201
199 0 0 R 202
199 1 1 R 203
200 0 0 R 204
200 1 1 R 204
201 0 0 R 179
201 1 1 R 205
202 0 0 R 100
202 1 1 R 206
203 0 0 R 207
203 1 1 R 194
204 0 0 R 160
204 1 1 L 208
205 0 0 R 64
205 1 1 R 209
206 0 0 R 170
206 1 1 R 204
207 0 0 R 126
207 1 1 R 210
208 0 0 R 144
208 1 1 R 165
209 0 0 R 102
209 1 1 R 64
210 0 0 R 126
210 1 1 R 158
"

-- ../docs/papers/k211-patel/K211-review-by-email/K211.tm: 211 working states, halt label 211, 422 rows
def k211Std : List StdEntry :=
  [some (1, .right, 1), some (1, .right, 0),  -- state 0
   some (0, .right, 2), some (0, .right, 0),  -- state 1
   some (1, .right, 3), some (1, .left, 4),  -- state 2
   some (1, .left, 5), some (1, .left, 6),  -- state 3
   some (0, .left, 5), some (1, .left, 4),  -- state 4
   some (0, .left, 7), some (1, .left, 4),  -- state 5
   some (0, .left, 8), some (0, .left, 9),  -- state 6
   some (1, .right, 10), some (0, .left, 7),  -- state 7
   some (0, .left, 7), some (0, .left, 8),  -- state 8
   some (1, .left, 6), some (1, .left, 9),  -- state 9
   some (0, .right, 10), some (0, .right, 11),  -- state 10
   some (0, .left, 12), some (0, .right, 11),  -- state 11
   some (1, .left, 13), some (0, .left, 13),  -- state 12
   some (0, .left, 13), some (1, .left, 14),  -- state 13
   some (0, .left, 15), some (1, .left, 14),  -- state 14
   some (0, .right, 16), some (1, .right, 17),  -- state 15
   some (1, .right, 16), some (1, .left, 18),  -- state 16
   some (0, .left, 14), some (0, .left, 19),  -- state 17
   some (0, .right, 20), some (1, .left, 15),  -- state 18
   some (0, .right, 21), some (0, .left, 20),  -- state 19
   some (0, .left, 14), some (0, .left, 17),  -- state 20
   some (0, .right, 21), some (1, .right, 22),  -- state 21
   some (0, .right, 23), some (1, .right, 24),  -- state 22
   some (0, .right, 25), some (1, .right, 26),  -- state 23
   some (0, .right, 27), some (1, .right, 28),  -- state 24
   some (0, .right, 29), some (0, .left, 5),  -- state 25
   some (0, .right, 30), some (1, .right, 31),  -- state 26
   some (0, .right, 32), some (1, .right, 33),  -- state 27
   some (0, .right, 34), some (1, .right, 35),  -- state 28
   some (0, .left, 36), some (0, .right, 37),  -- state 29
   some (0, .right, 38), some (1, .right, 39),  -- state 30
   some (0, .right, 38), some (1, .right, 40),  -- state 31
   some (0, .right, 41), some (1, .right, 42),  -- state 32
   some (0, .right, 43), some (1, .right, 44),  -- state 33
   some (0, .right, 45), some (1, .right, 46),  -- state 34
   some (0, .right, 40), some (1, .right, 47),  -- state 35
   some (0, .left, 28), some (1, .right, 48),  -- state 36
   some (0, .right, 49), some (1, .right, 37),  -- state 37
   some (0, .left, 36), some (0, .right, 50),  -- state 38
   some (0, .right, 29), some (1, .left, 51),  -- state 39
   some (0, .left, 52), some (1, .left, 53),  -- state 40
   some (0, .right, 29), some (1, .right, 54),  -- state 41
   some (0, .right, 55), some (1, .right, 39),  -- state 42
   some (0, .right, 56), some (0, .right, 57),  -- state 43
   some (0, .right, 58), some (0, .left, 12),  -- state 44
   some (0, .right, 56), some (0, .right, 59),  -- state 45
   some (0, .right, 60), some (1, .right, 61),  -- state 46
   some (0, .right, 62), some (1, .right, 63),  -- state 47
   some (0, .right, 64), some (1, .right, 65),  -- state 48
   some (0, .right, 12), some (1, .right, 49),  -- state 49
   some (0, .right, 66), some (1, .right, 50),  -- state 50
   some (0, .right, 67), some (1, .left, 68),  -- state 51
   some (0, .right, 69), some (1, .right, 70),  -- state 52
   some (0, .right, 43), some (1, .right, 71),  -- state 53
   some (0, .right, 69), some (1, .right, 72),  -- state 54
   some (0, .left, 73), some (1, .left, 54),  -- state 55
   some (0, .left, 74), some (0, .right, 0),  -- state 56
   some (0, .right, 75), some (1, .right, 57),  -- state 57
   some (0, .right, 76), some (0, .right, 59),  -- state 58
   some (0, .right, 77), some (1, .right, 59),  -- state 59
   some (0, .right, 45), some (1, .right, 78),  -- state 60
   some (0, .right, 79), some (1, .right, 68),  -- state 61
   some (0, .right, 80), some (1, .right, 211),  -- state 62
   some (0, .left, 81), some (1, .right, 53),  -- state 63
   some (0, .left, 82), some (1, .left, 83),  -- state 64
   some (0, .right, 84), some (1, .right, 85),  -- state 65
   some (0, .right, 59), some (1, .right, 66),  -- state 66
   some (0, .right, 56), some (0, .right, 77),  -- state 67
   some (0, .right, 86), some (1, .right, 53),  -- state 68
   some (0, .right, 76), some (0, .right, 66),  -- state 69
   some (0, .left, 27), some (1, .right, 87),  -- state 70
   some (0, .right, 88), some (0, .left, 12),  -- state 71
   some (0, .right, 89), some (0, .left, 90),  -- state 72
   some (0, .right, 91), some (1, .right, 90),  -- state 73
   some (1, .right, 74), some (1, .left, 13),  -- state 74
   some (0, .right, 50), some (1, .right, 75),  -- state 75
   some (0, .left, 74), some (0, .right, 92),  -- state 76
   some (0, .right, 93), some (1, .right, 77),  -- state 77
   some (0, .right, 36), some (1, .right, 94),  -- state 78
   some (0, .right, 73), some (1, .right, 95),  -- state 79
   some (0, .right, 96), some (1, .right, 97),  -- state 80
   some (0, .right, 98), some (1, .right, 99),  -- state 81
   some (0, .left, 100), some (1, .left, 101),  -- state 82
   some (0, .right, 102), some (1, .right, 103),  -- state 83
   some (0, .right, 104), some (1, .right, 105),  -- state 84
   some (0, .right, 106), some (1, .right, 80),  -- state 85
   some (0, .right, 107), some (1, .right, 108),  -- state 86
   some (0, .right, 109), some (0, .left, 12),  -- state 87
   some (0, .left, 41), some (1, .left, 86),  -- state 88
   some (0, .right, 110), some (1, .right, 111),  -- state 89
   some (0, .right, 40), some (0, .left, 12),  -- state 90
   some (0, .right, 56), some (0, .right, 93),  -- state 91
   some (0, .right, 112), some (1, .right, 92),  -- state 92
   some (0, .right, 37), some (1, .right, 93),  -- state 93
   some (0, .right, 113), some (1, .right, 114),  -- state 94
   some (0, .right, 115), some (1, .right, 116),  -- state 95
   some (0, .right, 117), some (1, .right, 43),  -- state 96
   some (0, .right, 118), some (1, .right, 119),  -- state 97
   some (0, .right, 32), some (1, .right, 120),  -- state 98
   some (0, .right, 121), some (1, .right, 122),  -- state 99
   some (0, .right, 104), some (1, .right, 123),  -- state 100
   some (0, .right, 124), some (1, .right, 125),  -- state 101
   some (0, .right, 126), some (1, .right, 127),  -- state 102
   some (0, .right, 128), some (1, .right, 129),  -- state 103
   some (0, .right, 79), some (1, .right, 130),  -- state 104
   some (0, .right, 79), some (1, .right, 131),  -- state 105
   some (0, .right, 132), some (1, .right, 133),  -- state 106
   some (0, .right, 56), some (0, .right, 75),  -- state 107
   some (0, .right, 109), some (1, .right, 55),  -- state 108
   some (0, .right, 76), some (0, .right, 93),  -- state 109
   some (0, .right, 43), some (0, .left, 11),  -- state 110
   some (0, .right, 55), some (1, .right, 90),  -- state 111
   some (1, .right, 0), some (1, .right, 92),  -- state 112
   some (0, .right, 81), some (1, .right, 73),  -- state 113
   some (0, .left, 134), some (1, .right, 105),  -- state 114
   some (0, .right, 135), some (1, .right, 87),  -- state 115
   some (0, .right, 136), some (1, .right, 137),  -- state 116
   some (0, .right, 107), some (1, .right, 119),  -- state 117
   some (0, .left, 138), some (0, .left, 13),  -- state 118
   some (0, .right, 110), some (0, .left, 8),  -- state 119
   some (0, .right, 139), some (1, .right, 105),  -- state 120
   some (0, .right, 140), some (1, .right, 137),  -- state 121
   some (0, .right, 136), some (1, .right, 141),  -- state 122
   some (0, .right, 142), some (1, .right, 128),  -- state 123
   some (0, .right, 109), some (1, .right, 109),  -- state 124
   some (0, .right, 143), some (1, .right, 144),  -- state 125
   some (0, .right, 105), some (1, .right, 104),  -- state 126
   some (0, .right, 99), some (1, .right, 124),  -- state 127
   some (0, .right, 127), some (1, .right, 99),  -- state 128
   some (0, .right, 64), some (1, .right, 109),  -- state 129
   some (0, .right, 145), some (1, .right, 33),  -- state 130
   some (0, .right, 51), some (1, .right, 139),  -- state 131
   some (0, .right, 63), some (1, .right, 146),  -- state 132
   some (0, .right, 147), some (1, .right, 148),  -- state 133
   some (0, .right, 149), some (1, .right, 150),  -- state 134
   some (0, .left, 36), some (0, .right, 49),  -- state 135
   some (0, .right, 151), some (1, .right, 152),  -- state 136
   some (0, .right, 55), some (1, .right, 140),  -- state 137
   some (0, .right, 86), some (1, .right, 151),  -- state 138
   some (0, .right, 43), some (1, .right, 153),  -- state 139
   some (0, .right, 135), some (1, .left, 70),  -- state 140
   some (0, .right, 55), some (1, .right, 154),  -- state 141
   some (0, .right, 155), some (1, .right, 156),  -- state 142
   some (0, .right, 157), some (1, .right, 158),  -- state 143
   some (0, .left, 159), some (1, .right, 160),  -- state 144
   some (0, .right, 45), some (1, .left, 138),  -- state 145
   some (0, .right, 99), some (1, .right, 161),  -- state 146
   some (0, .right, 144), some (1, .right, 134),  -- state 147
   some (0, .right, 111), some (1, .right, 51),  -- state 148
   some (0, .right, 156), some (1, .right, 162),  -- state 149
   some (0, .right, 80), some (1, .right, 118),  -- state 150
   some (0, .right, 91), some (1, .right, 88),  -- state 151
   some (0, .left, 52), some (1, .right, 163),  -- state 152
   some (0, .right, 152), some (0, .left, 12),  -- state 153
   some (0, .right, 164), some (0, .left, 12),  -- state 154
   some (0, .right, 105), some (1, .right, 61),  -- state 155
   some (0, .right, 99), some (1, .left, 103),  -- state 156
   some (0, .right, 61), some (1, .right, 83),  -- state 157
   some (0, .right, 165), some (1, .right, 166),  -- state 158
   some (0, .right, 127), some (1, .right, 167),  -- state 159
   some (0, .right, 61), some (1, .right, 104),  -- state 160
   some (0, .right, 81), some (1, .right, 126),  -- state 161
   some (0, .right, 168), some (1, .right, 169),  -- state 162
   some (0, .right, 52), some (1, .left, 39),  -- state 163
   some (0, .right, 124), some (1, .right, 124),  -- state 164
   some (0, .right, 84), some (1, .right, 156),  -- state 165
   some (0, .right, 170), some (1, .right, 156),  -- state 166
   some (0, .right, 114), some (1, .right, 171),  -- state 167
   some (0, .right, 99), some (1, .right, 172),  -- state 168
   some (0, .right, 173), some (1, .right, 174),  -- state 169
   some (0, .right, 104), some (1, .right, 61),  -- state 170
   some (0, .right, 102), some (1, .right, 175),  -- state 171
   some (0, .right, 165), some (1, .right, 176),  -- state 172
   some (0, .right, 177), some (1, .right, 178),  -- state 173
   some (0, .right, 179), some (1, .right, 180),  -- state 174
   some (0, .right, 181), some (1, .right, 104),  -- state 175
   some (0, .right, 124), some (1, .right, 166),  -- state 176
   some (0, .right, 182), some (1, .right, 183),  -- state 177
   some (0, .left, 184), some (1, .right, 185),  -- state 178
   some (0, .left, 186), some (1, .left, 83),  -- state 179
   some (0, .right, 178), some (1, .right, 145),  -- state 180
   some (0, .right, 82), some (1, .right, 178),  -- state 181
   some (0, .right, 187), some (1, .right, 159),  -- state 182
   some (0, .right, 186), some (1, .right, 188),  -- state 183
   some (0, .right, 179), some (1, .right, 189),  -- state 184
   some (0, .right, 82), some (1, .right, 99),  -- state 185
   some (0, .right, 168), some (1, .right, 82),  -- state 186
   some (0, .right, 124), some (1, .right, 179),  -- state 187
   some (0, .right, 128), some (1, .right, 190),  -- state 188
   some (0, .right, 179), some (1, .right, 191),  -- state 189
   some (0, .right, 192), some (1, .right, 184),  -- state 190
   some (0, .right, 193), some (1, .right, 194),  -- state 191
   some (0, .right, 195), some (1, .right, 196),  -- state 192
   some (0, .right, 185), some (1, .right, 178),  -- state 193
   some (0, .right, 197), some (1, .right, 193),  -- state 194
   some (0, .right, 198), some (1, .right, 181),  -- state 195
   some (0, .right, 142), some (1, .right, 199),  -- state 196
   some (0, .right, 179), some (1, .right, 200),  -- state 197
   some (0, .right, 101), some (1, .right, 201),  -- state 198
   some (0, .right, 202), some (1, .right, 203),  -- state 199
   some (0, .right, 204), some (1, .right, 204),  -- state 200
   some (0, .right, 179), some (1, .right, 205),  -- state 201
   some (0, .right, 100), some (1, .right, 206),  -- state 202
   some (0, .right, 207), some (1, .right, 194),  -- state 203
   some (0, .right, 160), some (1, .left, 208),  -- state 204
   some (0, .right, 64), some (1, .right, 209),  -- state 205
   some (0, .right, 170), some (1, .right, 204),  -- state 206
   some (0, .right, 126), some (1, .right, 210),  -- state 207
   some (0, .right, 144), some (1, .right, 165),  -- state 208
   some (0, .right, 102), some (1, .right, 64),  -- state 209
   some (0, .right, 126), some (1, .right, 158),  -- state 210
   none, none]  -- state 211


#eval decide (parseTM k211String = some k211Std)
#eval (parseTM k211String).map List.length
#eval ((parseTM k211String).getD []).take 4

end Exec
