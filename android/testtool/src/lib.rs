//! QR codes between the computer and the signer app: requests out and replies in as animated codes
//! (winterlock-parts), and the reader for a camera's pictures. The browser app (app/) and the test
//! page in www/ call it as wasm. A successful decode says nothing about authorization or authenticity.
use wasm_bindgen::prelude::*;

type R<T> = Result<T, String>;

/// A QR code's modules: the first byte its width, then one byte a module (1 dark), row by row.
pub fn qr_modules(text: &str) -> R<Vec<u8>> {
    let code = qrcode::QrCode::with_error_correction_level(text.as_bytes(), qrcode::EcLevel::M)
        .map_err(|e| e.to_string())?;
    let w = code.width();
    let mut out = Vec::with_capacity(1 + w * w);
    out.push(w as u8);
    out.extend(
        code.to_colors()
            .iter()
            .map(|c| (*c == qrcode::Color::Dark) as u8),
    );
    Ok(out)
}

/// The texts of the QR codes in a greyscale picture (one byte a pixel, row by row).
pub fn scan(grey: &[u8], width: usize, height: usize) -> Vec<String> {
    if width == 0 || height == 0 || width.checked_mul(height).is_none_or(|n| n > grey.len()) {
        return Vec::new();
    }
    let mut img =
        rqrr::PreparedImage::prepare_from_greyscale(width, height, |x, y| grey[y * width + x]);
    img.detect_grids()
        .iter()
        .filter_map(|g| g.decode().ok().map(|(_, text)| text))
        .collect()
}

// --- for JavaScript ---

fn js<T>(r: R<T>) -> Result<T, JsError> {
    r.map_err(|e| JsError::new(&e))
}

#[wasm_bindgen(js_name = qrModules)]
pub fn qr_modules_js(text: &str) -> Result<Vec<u8>, JsError> {
    js(qr_modules(text))
}

#[wasm_bindgen(js_name = scan)]
pub fn scan_js(grey: &[u8], width: usize, height: usize) -> Vec<String> {
    scan(grey, width, height)
}

/// A request's animated code.
#[wasm_bindgen(js_name = RequestCode)]
pub struct RequestCodeJs(winterlock_parts::Sender);

#[wasm_bindgen(js_class = RequestCode)]
impl RequestCodeJs {
    #[wasm_bindgen(constructor)]
    pub fn new(request: &[u8]) -> Result<RequestCodeJs, JsError> {
        js(winterlock_parts::Sender::new(request)).map(Self)
    }

    pub fn parts(&self) -> usize {
        self.0.parts()
    }

    /// The next code's text. It never runs out.
    // The page calls this as `code.next()`. It is no Iterator: it never ends and can fail.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Result<String, JsError> {
        js(self.0.next_part())
    }
}

/// The phone's reply, put back together from its animated code.
#[wasm_bindgen(js_name = Answer)]
#[derive(Default)]
pub struct AnswerJs(winterlock_parts::Collector);

#[wasm_bindgen(js_class = Answer)]
impl AnswerJs {
    #[wasm_bindgen(constructor)]
    pub fn new() -> AnswerJs {
        AnswerJs::default()
    }

    /// Takes one code's text; JSON progress: {"have": parts resolved, "of": parts, "done"}.
    pub fn take(&mut self, text: &str) -> Result<String, JsError> {
        let p = js(self.0.take(text))?;
        Ok(format!(r#"{{"have":{},"of":{},"done":{}}}"#, p.have, p.of, p.done))
    }

    /// The reply's bytes; an error until every part is in.
    pub fn bytes(&self) -> Result<Vec<u8>, JsError> {
        js(self.0.message().map(<[u8]>::to_vec))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Keep a Rust-generated test frame for the JVM's ZXing reader.
    #[test]
    fn phone_qr_fixture() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../rust/fixtures");
        let mut sample = vec![0x58, 0x80]; // CBOR byte string, 128 bytes
        sample.extend(0..128);
        let text = ur::ur::encode(&sample, &ur::Type::Bytes).to_uppercase();
        let m = qr_modules(&text).unwrap();
        let width = m[0] as usize;
        let rows: String = m[1..]
            .chunks_exact(width)
            .map(|row| {
                row.iter()
                    .map(|&bit| if bit == 1 { '1' } else { '0' })
                    .collect::<String>()
                    + "\n"
            })
            .collect();
        for (name, data) in [
            ("diagnostic.txt", text + "\n"),
            ("diagnostic.modules.txt", rows),
        ] {
            let path = dir.join(name);
            if std::env::var_os("WRITE_FIXTURES").is_some() {
                std::fs::write(&path, &data).unwrap();
            }
            assert_eq!(std::fs::read_to_string(path).unwrap(), data);
        }
    }

    #[test]
    fn malformed_frame_dimensions_are_rejected() {
        assert!(scan(&[], 0, 0).is_empty());
        assert!(scan(&[1; 16], 4, 5).is_empty());
        assert!(scan(&[1; 16], usize::MAX, 2).is_empty());
    }

    #[test]
    fn qr_codes_draw_and_scan() {
        let text = "WINTERLOCK QR DIAGNOSTIC".to_owned();
        let m = qr_modules(&text).unwrap();
        let w = m[0] as usize;
        let (scale, quiet) = (4, 4);
        let side = (w + 2 * quiet) * scale;
        let mut grey = vec![255u8; side * side];
        for y in 0..w {
            for x in 0..w {
                if m[1 + y * w + x] == 1 {
                    for dy in 0..scale {
                        for dx in 0..scale {
                            grey[((y + quiet) * scale + dy) * side + (x + quiet) * scale + dx] = 0;
                        }
                    }
                }
            }
        }
        assert_eq!(scan(&grey, side, side), vec![text]);
    }
}
