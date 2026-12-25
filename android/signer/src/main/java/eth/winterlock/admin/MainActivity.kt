package eth.winterlock.admin

import android.os.Bundle
import android.view.WindowManager
import androidx.activity.ComponentActivity
import eth.winterlock.admin.core.diagnosticCode

/** The plain package shows this screen. SignerActivity is the testnet signer. Never open a previous installation's data. */
class MainActivity : ComponentActivity() {
    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        window.addFlags(WindowManager.LayoutParams.FLAG_SECURE)
        val page = Page(this)
        page.title(getString(R.string.app_name))
        page.warn(getString(R.string.signing_disabled))
        page.text(getString(R.string.diagnostic_limits))
        page.text(getString(R.string.data_warning))
        page.heading(getString(R.string.qr_title))
        page.note(getString(R.string.qr_summary))
        val qr = QrView(this)
        qr.contentDescription = getString(R.string.qr_description)
        qr.show(qrBitmap(diagnosticCode()))
        page.add(qr)
        page.note(getString(R.string.build_version, BuildConfig.VERSION_NAME))
        setContentView(page.view)
    }
}
