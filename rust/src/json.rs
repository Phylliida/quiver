//! Minimal JSON values: writer (with optional indentation) and a parser for nested integer lists.

use crate::arith::Z;

#[derive(Clone, Debug)]
pub enum J {
    Null,
    Bool(bool),
    /// a number, already formatted
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    pub fn s(x: &str) -> J {
        J::Str(x.to_string())
    }
    pub fn u(x: usize) -> J {
        J::Num(x.to_string())
    }
    pub fn i(x: i64) -> J {
        J::Num(x.to_string())
    }
    /// a big integer: a JSON number, or a decimal string when `plain` (the page's toPlain convention)
    pub fn z(x: &Z, plain: bool) -> J {
        if plain {
            J::Str(x.to_string())
        } else {
            J::Num(x.to_string())
        }
    }
    pub fn zvec(v: &[Z], plain: bool) -> J {
        J::Arr(v.iter().map(|x| J::z(x, plain)).collect())
    }
    pub fn zmat(m: &[Vec<Z>], plain: bool) -> J {
        J::Arr(m.iter().map(|r| J::zvec(r, plain)).collect())
    }
    pub fn uvec(v: &[usize]) -> J {
        J::Arr(v.iter().map(|&x| J::u(x)).collect())
    }
    pub fn f(x: f64) -> J {
        if x.is_finite() {
            J::Num(format!("{}", x))
        } else {
            J::Null
        }
    }
    pub fn obj(v: Vec<(&str, J)>) -> J {
        J::Obj(v.into_iter().map(|(k, x)| (k.to_string(), x)).collect())
    }

    pub fn dump(&self, indent: Option<usize>) -> String {
        let mut out = String::new();
        self.write(&mut out, indent, 0);
        out
    }

    fn write(&self, out: &mut String, indent: Option<usize>, level: usize) {
        match self {
            J::Null => out.push_str("null"),
            J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            J::Num(s) => out.push_str(s),
            J::Str(s) => esc(s, out),
            J::Arr(v) => {
                if v.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (i, x) in v.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                        if indent.is_none() {
                            out.push(' ');
                        }
                    }
                    nl(out, indent, level + 1);
                    x.write(out, indent, level + 1);
                }
                nl(out, indent, level);
                out.push(']');
            }
            J::Obj(v) => {
                if v.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push('{');
                for (i, (k, x)) in v.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                        if indent.is_none() {
                            out.push(' ');
                        }
                    }
                    nl(out, indent, level + 1);
                    esc(k, out);
                    out.push_str(": ");
                    x.write(out, indent, level + 1);
                }
                nl(out, indent, level);
                out.push('}');
            }
        }
    }
}

fn nl(out: &mut String, indent: Option<usize>, level: usize) {
    if let Some(w) = indent {
        out.push('\n');
        for _ in 0..w * level {
            out.push(' ');
        }
    }
}

fn esc(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// parsed nested list of integers
#[derive(Clone, Debug)]
pub enum IntTree {
    Int(Z),
    List(Vec<IntTree>),
}

/// parse a (Python- or JSON-style) nested list of integers, e.g. "[[0,1],[-1,0]]" or "(1, -2, 3)". Integers may also
/// be quoted strings (the page sends BigInts as decimal strings).
pub fn parse_int_tree(s: &str) -> Result<IntTree, String> {
    let b = s.as_bytes();
    let mut pos = 0;
    let t = parse_value(b, &mut pos)?;
    skip_ws(b, &mut pos);
    if pos != b.len() {
        return Err(format!("unexpected trailing input at offset {}", pos));
    }
    Ok(t)
}

fn skip_ws(b: &[u8], pos: &mut usize) {
    while *pos < b.len() && (b[*pos] as char).is_ascii_whitespace() {
        *pos += 1;
    }
}

fn parse_value(b: &[u8], pos: &mut usize) -> Result<IntTree, String> {
    skip_ws(b, pos);
    if *pos >= b.len() {
        return Err("unexpected end of input".into());
    }
    let c = b[*pos];
    if c == b'[' || c == b'(' {
        let close = if c == b'[' { b']' } else { b')' };
        *pos += 1;
        let mut items = vec![];
        loop {
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == close {
                *pos += 1;
                break;
            }
            items.push(parse_value(b, pos)?);
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b',' {
                *pos += 1;
                continue;
            }
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == close {
                *pos += 1;
                break;
            }
            return Err(format!("expected ',' or closing bracket at offset {}", pos));
        }
        return Ok(IntTree::List(items));
    }
    let quoted = c == b'"' || c == b'\'';
    if quoted {
        *pos += 1;
        skip_ws(b, pos);
    }
    let start = *pos;
    if *pos < b.len() && (b[*pos] == b'-' || b[*pos] == b'+') {
        *pos += 1;
    }
    while *pos < b.len() && b[*pos].is_ascii_digit() {
        *pos += 1;
    }
    let txt = std::str::from_utf8(&b[start..*pos]).unwrap();
    if txt.is_empty() || txt == "-" || txt == "+" {
        return Err(format!("expected an integer at offset {}", start));
    }
    if quoted {
        skip_ws(b, pos);
        if *pos >= b.len() || b[*pos] != c {
            return Err(format!("unterminated string at offset {}", start));
        }
        *pos += 1;
    }
    let txt = txt.strip_prefix('+').unwrap_or(txt);
    txt.parse::<Z>().map(IntTree::Int).map_err(|e| format!("bad integer {:?}: {}", txt, e))
}

pub fn tree_to_vec(t: &IntTree) -> Result<Vec<Z>, String> {
    match t {
        IntTree::List(v) => v
            .iter()
            .map(|x| match x {
                IntTree::Int(z) => Ok(z.clone()),
                _ => Err("expected a flat list of integers".to_string()),
            })
            .collect(),
        _ => Err("expected a list".into()),
    }
}

pub fn tree_to_mat(t: &IntTree) -> Result<Vec<Vec<Z>>, String> {
    match t {
        IntTree::List(rows) => rows.iter().map(tree_to_vec).collect(),
        _ => Err("expected a list of rows".into()),
    }
}
